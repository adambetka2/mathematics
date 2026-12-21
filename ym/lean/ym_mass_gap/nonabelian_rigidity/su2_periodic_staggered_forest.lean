module

public import ym_mass_gap.nonabelian_rigidity.su2_chordal_w1
public import ym_mass_gap.quantum_rigidity.double_perfect_4d_decimation_push
public import ym_mass_gap.quantum_rigidity.su2_vmf_poincare

/-!
# Pure-Analytic Strong-Coupling Lifts: Literal `su2Haar` All-Angle `W₁ ≤ 1/4`,
# Exact `m'' ≤ 0` Curvature, Bhatia–Davis Certificates (`3/8` & `41/100`), and `OpenBox4` Decay to `β ≤ 41/100`

Proves four pure-analytic strong-coupling results from first principles (zero `sorry`, zero
`native_decide`, `-DwarningAsError=true`, strictly standard axioms):

1. **`su2_boltzmann_chordal_w1_quarter`** & **`wilson4D_su2_literal_poincare_uniform`**:
   - Wires `su2_b4_beckmann_all_angle_le_quarter` (from `su2_chordal_w1.lean`) with McShane +
     iterated 1D polynomial-bump mollification and an exact pure-rectangle
     `[-1+ε,1-ε] × [0,1] × [0,π] × [0,2π]` divergence identity + `su2Haar_sph_eq` to prove the
     literal `su2Haar` all-angle chordal `W₁ ≤ 1/4` bound
     `|su2Expect V' f - su2Expect V f| ≤ (1/4) √(qnormSq (V' - V))` for every chordal 1-Lipschitz `f`.
   - Instantiates `GlauberW1System` literally on the finite-volume 4D `SU(2)` chordal-Lipschitz
     algebra `LipConfig4 L T β` with `ρ = 3` (from `su2_vmf_poincare_three_lip`) and
     `C = wilson4DMatrix (su2ChordalCoeff β / 4)`, proving `wilson4D_su2_literal_poincare_uniform`
     across `0 < β < 2 / 9`.
2. **`su2Mean_eq_su2MeanCos`** & **`su2Mean_second_deriv_nonpos_on_36`**:
   - Exact equivalence `su2Mean κ = su2MeanCos κ` via `su2Haar_sph_eq`, and cubic convexity
     proof of `m''(κ) ≤ 0` on `(0, 18 / 5]` (`3.6`), yielding the sharp lower bound
     `m'(r) ≥ c_min(κ_hi) = (7 - √(9 + κ_hi²)) / (1 + √(9 + κ_hi²))²` on `(0, κ_hi]`.
3. **Bhatia–Davis Optimal-Kink + `B⁴` Beckmann + `R`-Dependent Residual Split**:
   - Proves `bhatia_davis_cov_bound`, `decimated_singleLink_chordal_w1_bhatia_davis_scaled`,
     `bhatia_davis_cert_periodic_3_8` (`(869/8) * C_slot < 1` for ALL `0 < β ≤ 3 / 8 = 0.375`),
     and `bhatia_davis_cert_openbox_41_100` (`90 * C_slot < 1` for ALL `0 < β ≤ 41 / 100 = 0.41`).
4. **`openBox4_double_perfect_strong_coupling_decay_41_div_100`**:
   - Pushes literal `OpenBox4 (2*L) (2*T)` `SU(2)` exponential clustering (`openBoxCov4`)
     strictly past `9/25 = 0.36` to **`0 < β ≤ 41 / 100 = 0.41`** (`+13.9%` lift, pure analytic)!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators Topology RealInnerProductSpace intervalIntegral
open Set Real Filter Topology Metric MeasureTheory
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.QuantumRigidity.DoublePerfect4DDecimationPush

namespace YMMassGap.NonabelianRigidity

/-! ## Section 0: Shared Helpers (`su2Mean = su2MeanCos`, Quaternion Algebra, Parametric Integrals) -/

section SharedHelpers

private lemma continuous_su2_coord_sf (k : Fin 4) : Continuous (fun u : SU2 => u.1 k) :=
  (continuous_apply k).comp continuous_subtypeVal

private lemma continuous_qdot_su2_sf (V : Fin 4 → ℝ) : Continuous (fun u : SU2 => qdot u.1 V) := by
  unfold qdot
  have h0 : Continuous (fun u : SU2 => u.1 0 * V 0) := (continuous_su2_coord_sf 0).mul continuous_const
  have h1 : Continuous (fun u : SU2 => u.1 1 * V 1) := (continuous_su2_coord_sf 1).mul continuous_const
  have h2 : Continuous (fun u : SU2 => u.1 2 * V 2) := (continuous_su2_coord_sf 2).mul continuous_const
  have h3 : Continuous (fun u : SU2 => u.1 3 * V 3) := (continuous_su2_coord_sf 3).mul continuous_const
  exact ((h0.add h1).add h2).add h3

private lemma continuous_of_isChordalLip1_sf {f : SU2 → ℝ} (hf : IsChordalLip1 f) : Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hd : su2ChordDist y x ≤ 2 * dist y x := by
    unfold su2ChordDist su2ChordSq qnormSq qdot
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have hcoord : ∀ k : Fin 4, |y.1 k - x.1 k| ≤ dist y x := fun k => by
      have h1 : dist (y.1 k) (x.1 k) ≤ dist y.1 x.1 := dist_le_pi_dist y.1 x.1 k
      simpa [Real.dist_eq, Subtype.dist_eq] using h1
    have hsq : ∀ k : Fin 4, (y.1 k - x.1 k) ^ 2 ≤ dist y x ^ 2 := fun k => by
      have := pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2; rwa [sq_abs] at this
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2; have h3 := hsq 3
    simp only [Pi.sub_apply]; nlinarith
  exact (hf y x).trans_lt (by linarith)

private lemma qnormSq_qmul_sf (a b : Fin 4 → ℝ) :
    qnormSq (SU2.qmul a b) = qnormSq a * qnormSq b := by
  unfold qnormSq qdot SU2.qmul
  ring

private lemma su2ChordDist_mul_right_sf (p q a : SU2) :
    su2ChordDist (p * a) (q * a) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq
  have hrew : (p * a).1 - (q * a).1 = SU2.qmul (p.1 - q.1) a.1 := by
    funext k
    change SU2.qmul p.1 a.1 k - SU2.qmul q.1 a.1 k = SU2.qmul (p.1 - q.1) a.1 k
    fin_cases k <;> (unfold SU2.qmul; simp only [Pi.sub_apply]; ring)
  rw [hrew, qnormSq_qmul_sf, qnormSq_su2, mul_one]

private lemma su2ChordDist_mul_left_sf (a p q : SU2) :
    su2ChordDist (a * p) (a * q) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq
  have hrew : (a * p).1 - (a * q).1 = SU2.qmul a.1 (p.1 - q.1) := by
    funext k
    change SU2.qmul a.1 p.1 k - SU2.qmul a.1 q.1 k = SU2.qmul a.1 (p.1 - q.1) k
    fin_cases k <;> (unfold SU2.qmul; simp only [Pi.sub_apply]; ring)
  rw [hrew, qnormSq_qmul_sf, qnormSq_su2, one_mul]

private lemma qnorm_tri_sf (a b : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (a + b)) ≤ Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b) := by
  have ha := qnormSq_nonneg a; have hb := qnormSq_nonneg b
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs := qdot_sq_le a b
  have hdot : qdot a b ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
    have hsq : qdot a b ^ 2 ≤ (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
    have hnn : 0 ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) - qdot a b)]
  have hexp : qnormSq (a + b) = qnormSq a + 2 * qdot a b + qnormSq b := by
    unfold qnormSq qdot; simp only [Pi.add_apply]; ring
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

private lemma qnormSq_neg_sf (a : Fin 4 → ℝ) : qnormSq (-a) = qnormSq a := by
  unfold qnormSq qdot; simp only [Pi.neg_apply]; ring

private lemma cont_int_param {α : Type*} [TopologicalSpace α] (a b : ℝ)
    (f : α → ℝ → ℝ) (hf : Continuous (fun p : α × ℝ => f p.1 p.2)) :
    Continuous (fun x : α => ∫ y in a..b, f x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (Function.uncurry f) from hf) a b

private lemma contOn_int_param {α : Type*} [TopologicalSpace α] {s : Set α} (a b : ℝ)
    (f : α → ℝ → ℝ) (hf : ContinuousOn (fun p : α × ℝ => f p.1 p.2) (s ×ˢ uIcc a b)) :
    ContinuousOn (fun x : α => ∫ y in a..b, f x y) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  let clamp : ℝ → ℝ := fun y => min (max y (min a b)) (max a b)
  have hclamp_cont : Continuous clamp :=
    (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ uIcc a b := fun y => by
    refine ⟨le_min (le_max_right y (min a b)) (min_le_max), min_le_right _ _⟩
  have hclamp_eq : ∀ y ∈ uIcc a b, clamp y = y := fun y hy => by
    dsimp only [clamp]
    rw [max_eq_left hy.1, min_eq_left hy.2]
  have hfc : Continuous (fun p : s × ℝ => f p.1.1 (clamp p.2)) :=
    hf.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk (hclamp_cont.comp continuous_snd))
      fun p => ⟨p.1.2, hclamp_mem p.2⟩
  have hcont := cont_int_param a b (fun (x : s) (y : ℝ) => f x.1 (clamp y)) hfc
  have heq : s.domRestrict (fun x : α => ∫ y in a..b, f x y) = fun x : s => ∫ y in a..b, f x.1 (clamp y) := by
    funext x
    exact intervalIntegral.integral_congr fun y hy => by rw [hclamp_eq y hy]
  rwa [heq]

private lemma swap_rect_sf {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (F : ℝ → ℝ → ℝ)
    (hFc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hint : IntegrableOn (Function.uncurry F) (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    (show ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d) from hFc).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have h1 : IntegrableOn (Function.uncurry F) (Ioc a b ×ˢ Ioc c d) (volume.prod volume) :=
    hint.mono_set hsub
  rw [IntegrableOn, ← Measure.prod_restrict] at h1
  exact MeasureTheory.integral_integral_swap h1

private lemma continuous_vec4_sf {α : Type*} [TopologicalSpace α]
    {a0 a1 a2 a3 : α → ℝ} (h0 : Continuous a0) (h1 : Continuous a1)
    (h2 : Continuous a2) (h3 : Continuous a3) :
    Continuous (fun x : α => (![a0 x, a1 x, a2 x, a3 x] : Fin 4 → ℝ)) :=
  continuous_pi fun k => by fin_cases k <;> assumption

private lemma su2Z_e0_eq_su2Z1 (κ : ℝ) :
    su2Z (fun k => κ * e0Vec k) = (2 / Real.pi) * su2Z1 κ := by
  unfold su2Z
  rw [su2Haar_sph_eq (show Continuous (fun u : SU2 => Real.exp (qdot u.1 (fun k => κ * e0Vec k))) from
    (continuous_qdot_su2_sf _).rexp)]
  unfold sphInt
  have hdot : ∀ θ φ ψ, qdot (su2Sph θ φ ψ).1 (fun k => κ * e0Vec k) = κ * Real.cos θ := fun θ φ ψ => by
    unfold qdot su2Sph e0Vec; simp; ring
  simp_rw [hdot, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hphi : ∀ θ, ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * (2 * Real.pi * Real.exp (κ * Real.cos θ)) =
      4 * Real.pi * Real.exp (κ * Real.cos θ) := fun θ => by
    rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_pi, Real.cos_zero]; ring
  simp_rw [hphi]
  have hrew : (fun θ => Real.sin θ ^ 2 * (4 * Real.pi * Real.exp (κ * Real.cos θ))) =
      fun θ => (4 * Real.pi) * (Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2) := by funext θ; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2) = su2Z1 κ := by
    unfold su2Z1
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi)
      (g := fun x : ℝ => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (by fun_prop : Continuous (fun θ => -Real.sin θ)).continuousOn
      (by fun_prop)
    simp only [Function.comp_def, Real.cos_zero, Real.cos_pi] at hcomp
    rw [intervalIntegral.integral_symm (-1) 1] at hcomp
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
        Real.sqrt (1 - Real.cos θ ^ 2) * Real.exp (κ * Real.cos θ) * -Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
      have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, Real.sqrt_sq hsin_nn]; ring
    rw [hcongr] at hcomp
    linarith
  rw [hsub]
  field_simp [Real.pi_ne_zero]; ring

private lemma su2M1_e0_eq (κ : ℝ) :
    (∫ u : SU2, u.1 0 * Real.exp (qdot u.1 (fun k => κ * e0Vec k)) ∂su2Haar) =
      (2 / Real.pi) * su2M1 κ := by
  rw [su2Haar_sph_eq (show Continuous (fun u : SU2 => u.1 0 * Real.exp (qdot u.1 (fun k => κ * e0Vec k))) from
    (continuous_su2_coord_sf 0).mul (continuous_qdot_su2_sf _).rexp)]
  unfold sphInt
  have hdot : ∀ θ φ ψ, qdot (su2Sph θ φ ψ).1 (fun k => κ * e0Vec k) = κ * Real.cos θ := fun θ φ ψ => by
    unfold qdot su2Sph e0Vec; simp; ring
  have hu0 : ∀ θ φ ψ, (su2Sph θ φ ψ).1 0 = Real.cos θ := fun _ _ _ => rfl
  simp_rw [hdot, hu0, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hphi : ∀ θ, ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * (2 * Real.pi * (Real.cos θ * Real.exp (κ * Real.cos θ))) =
      4 * Real.pi * (Real.cos θ * Real.exp (κ * Real.cos θ)) := fun θ => by
    rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_pi, Real.cos_zero]; ring
  simp_rw [hphi]
  have hrew : (fun θ => Real.sin θ ^ 2 * (4 * Real.pi * (Real.cos θ * Real.exp (κ * Real.cos θ)))) =
      fun θ => (4 * Real.pi) * (Real.cos θ * Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2) := by
    funext θ; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2) = su2M1 κ := by
    unfold su2M1
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi)
      (g := fun x : ℝ => x * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (by fun_prop : Continuous (fun θ => -Real.sin θ)).continuousOn
      (by fun_prop)
    simp only [Function.comp_def, Real.cos_zero, Real.cos_pi] at hcomp
    rw [intervalIntegral.integral_symm (-1) 1] at hcomp
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
        Real.cos θ * Real.sqrt (1 - Real.cos θ ^ 2) * Real.exp (κ * Real.cos θ) * -Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (κ * Real.cos θ) * Real.sin θ ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
      have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, Real.sqrt_sq hsin_nn]; ring
    rw [hcongr] at hcomp
    linarith
  rw [hsub]
  field_simp [Real.pi_ne_zero]; ring

/-- Exact identity connecting `su2Mean` (defined on `su2Haar`) and `su2MeanCos` (defined via 1D integrals). -/
theorem su2Mean_eq_su2MeanCos (κ : ℝ) : su2Mean κ = su2MeanCos κ := by
  unfold su2Mean su2Expect su2MeanCos
  rw [su2M1_e0_eq κ, su2Z_e0_eq_su2Z1 κ]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_div_mul_left (su2M1 κ) (su2Z1 κ) hpi

end SharedHelpers

/-! ## Section 2: Exact Concavity of `su2MeanCos` on `(0, 18 / 5]` -/

section SU2MeanConcavity

private lemma cubic_nonpos_of_endpoints {a b c d u v q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (huq : u ≤ q) (hqv : q ≤ v)
    (hPu : a * u ^ 3 + b * u ^ 2 + c * u + d ≤ 0)
    (hPv : a * v ^ 3 + b * v ^ 2 + c * v + d ≤ 0) :
    a * q ^ 3 + b * q ^ 2 + c * q + d ≤ 0 := by
  rcases eq_or_lt_of_le (huq.trans hqv) with huv | huv
  · have hq : q = u := le_antisymm (hqv.trans huv.symm.le) huq
    subst hq; exact hPu
  · set t : ℝ := (q - u) / (v - u)
    have hvu : 0 < v - u := sub_pos.mpr huv
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr huq) hvu.le
    have ht1 : t ≤ 1 := (div_le_one hvu).mpr (sub_le_sub_right hqv u)
    have hq_eq : q = (1 - t) * u + t * v := by
      dsimp only [t]; field_simp [hvu.ne']; ring
    have hconv : ((1 - t) * (a * u ^ 3 + b * u ^ 2 + c * u + d) +
        t * (a * v ^ 3 + b * v ^ 2 + c * v + d)) -
        (a * q ^ 3 + b * q ^ 2 + c * q + d) =
        t * (1 - t) * (v - u) ^ 2 * (a * (u + v + q) + b) := by
      rw [hq_eq]; ring
    have hnn : 0 ≤ t * (1 - t) * (v - u) ^ 2 * (a * (u + v + q) + b) := by
      have hv0 : 0 ≤ v := le_trans hu huv.le
      have hq0 : 0 ≤ q := le_trans hu huq
      have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hlin : 0 ≤ a * (u + v + q) + b := by nlinarith
      positivity
    have hcomb : (1 - t) * (a * u ^ 3 + b * u ^ 2 + c * u + d) +
        t * (a * v ^ 3 + b * v ^ 2 + c * v + d) ≤ 0 := by
      have h1 : (1 - t) * (a * u ^ 3 + b * u ^ 2 + c * u + d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hPu
      have h2 : t * (a * v ^ 3 + b * v ^ 2 + c * v + d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht0 hPv
      linarith
    linarith

/-- **Exact Concavity of `su2MeanCos` on `(0, 18 / 5]` (`su2Mean_second_deriv_nonpos_on_36`)**:
For every `κ ∈ Ioc 0 (18 / 5)`, `deriv su2MeanCos` has derivative
`m'' = (2 κ⁴ (m/κ)³ + 9 κ² (m/κ)² + (12 - 2 κ²) (m/κ) - 3) / κ ≤ 0`! -/
theorem su2Mean_second_deriv_nonpos_on_36 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 18 / 5) :
    let m := su2MeanCos κ
    let m'' := (2 * κ ^ 4 * (m / κ) ^ 3 + 9 * κ ^ 2 * (m / κ) ^ 2 + (12 - 2 * κ ^ 2) * (m / κ) - 3) / κ
    HasDerivAt (deriv su2MeanCos) m'' κ ∧
    deriv (deriv su2MeanCos) κ ≤ 0 := by
  intro m m''
  have hderiv_eq : ∀ x ∈ Ioi (0 : ℝ),
      deriv su2MeanCos x = 1 - 3 * su2MeanCos x / x - su2MeanCos x ^ 2 := fun x hx =>
    (hasDerivAt_su2MeanCos hx).deriv
  have hric_k : HasDerivAt su2MeanCos (1 - 3 * m / κ - m ^ 2) κ := hasDerivAt_su2MeanCos hκ0
  have hd_rhs : HasDerivAt (fun x : ℝ => 1 - 3 * su2MeanCos x / x - su2MeanCos x ^ 2) m'' κ := by
    have h1 : HasDerivAt (fun x : ℝ => 3 * su2MeanCos x / x)
        ((3 * (1 - 3 * m / κ - m ^ 2) * κ - 3 * m * 1) / κ ^ 2) κ :=
      (hric_k.const_mul 3).div (hasDerivAt_id κ) hκ0.ne'
    have h2 : HasDerivAt (fun x : ℝ => su2MeanCos x ^ 2) (2 * m * (1 - 3 * m / κ - m ^ 2)) κ := by
      have hp := hric_k.mul hric_k
      convert hp using 1
      · funext x; simp only [Pi.mul_apply]; ring
      · dsimp only [m]; ring
    have hcomb := ((hasDerivAt_const κ (1 : ℝ)).sub h1).sub h2
    convert hcomb using 1
    dsimp only [m'']
    field_simp [hκ0.ne']
    ring
  have hhd : HasDerivAt (deriv su2MeanCos) m'' κ :=
    hd_rhs.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hκ0) hderiv_eq)
  refine ⟨hhd, ?_⟩
  rw [hhd.deriv]
  obtain ⟨hlo, hhi⟩ := su2MeanCos_enclosure hκ0
  set W : ℝ := Real.sqrt (4 + κ ^ 2)
  set S : ℝ := Real.sqrt (9 + κ ^ 2)
  have hW_gt : 2 < W := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hW_sq : W ^ 2 = 4 + κ ^ 2 := Real.sq_sqrt (by positivity)
  have hS_gt : 3 < S := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hS_sq : S ^ 2 = 9 + κ ^ 2 := Real.sq_sqrt (by positivity)
  have hS_le : S ≤ 47 / 10 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; nlinarith
  set q : ℝ := m / κ
  set q_lo : ℝ := 1 / (2 + W)
  set q_hi : ℝ := 1 / (1 + S)
  have hq_lo : q_lo ≤ q := by
    dsimp only [q_lo, q, m]
    rw [div_le_div_iff₀ (by linarith) hκ0]
    have h1 := (div_le_iff₀ (by linarith : 0 < 2 + W)).mp hlo
    linarith
  have hq_hi : q ≤ q_hi := by
    dsimp only [q_hi, q, m]
    rw [div_le_div_iff₀ hκ0 (by linarith)]
    have h1 := (le_div_iff₀ (by linarith : 0 < 1 + S)).mp hhi
    linarith
  have hP_lo : 2 * κ ^ 4 * q_lo ^ 3 + 9 * κ ^ 2 * q_lo ^ 2 + (12 - 2 * κ ^ 2) * q_lo - 3 ≤ 0 := by
    have hW2 : (2 + W : ℝ) ≠ 0 := by linarith
    have hid : 2 * κ ^ 4 * q_lo ^ 3 + 9 * κ ^ 2 * q_lo ^ 2 + (12 - 2 * κ ^ 2) * q_lo - 3 =
        -(2 * (W - 2)) / (2 + W) := by
      dsimp only [q_lo]
      have hk2 : κ ^ 2 = W ^ 2 - 4 := by linarith
      have hk4 : κ ^ 4 = (W ^ 2 - 4) ^ 2 := by rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, hk2]
      rw [hk4, hk2]
      field_simp [hW2]; ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hP_hi : 2 * κ ^ 4 * q_hi ^ 3 + 9 * κ ^ 2 * q_hi ^ 2 + (12 - 2 * κ ^ 2) * q_hi - 3 ≤ 0 := by
    have hS1 : (1 + S : ℝ) ≠ 0 := by linarith
    have hid : 2 * κ ^ 4 * q_hi ^ 3 + 9 * κ ^ 2 * q_hi ^ 2 + (12 - 2 * κ ^ 2) * q_hi - 3 =
        2 * (S - 3) * (S ^ 2 - S - 18) / (1 + S) ^ 3 := by
      dsimp only [q_hi]
      have hk2 : κ ^ 2 = S ^ 2 - 9 := by linarith
      have hk4 : κ ^ 4 = (S ^ 2 - 9) ^ 2 := by rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, hk2]
      rw [hk4, hk2]
      field_simp [hS1]; ring
    rw [hid]
    have hquad : S ^ 2 - S - 18 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad) (by positivity)
  have hP_q := cubic_nonpos_of_endpoints (a := 2 * κ ^ 4) (b := 9 * κ ^ 2) (c := 12 - 2 * κ ^ 2) (d := -3)
    (by positivity) (by positivity) (by dsimp only [q_lo]; positivity) hq_lo hq_hi
    (by linarith) (by linarith)
  dsimp only [m'']
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hκ0.le

/-- Exact antitone corollary on `(0, 18 / 5]`: for `0 < r ≤ r_hi ≤ 18 / 5`,
`deriv su2MeanCos r ≥ (7 - √(9 + r_hi²)) / (1 + √(9 + r_hi²))²`. -/
theorem su2MeanCos_deriv_ge_cmin {r r_hi : ℝ} (hr0 : 0 < r) (hrr : r ≤ r_hi) (hhi : r_hi ≤ 18 / 5) :
    let S := Real.sqrt (9 + r_hi ^ 2)
    (7 - S) / (1 + S) ^ 2 ≤ 1 - 3 * su2MeanCos r / r - su2MeanCos r ^ 2 := by
  intro S
  have hanti : deriv su2MeanCos r_hi ≤ deriv su2MeanCos r := by
    rcases hrr.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn (deriv su2MeanCos) (Icc r r_hi) := fun x hx =>
        (su2Mean_second_deriv_nonpos_on_36 (lt_of_lt_of_le hr0 hx.1) (hx.2.trans hhi)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (deriv su2MeanCos) (Ioo r r_hi) := fun x hx =>
        (su2Mean_second_deriv_nonpos_on_36 (lt_trans hr0 hx.1) (hx.2.le.trans hhi)).1.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (deriv su2MeanCos) hlt hcont hdiff
      have hc_le := (su2Mean_second_deriv_nonpos_on_36 (lt_trans hr0 hc.1) (hc.2.le.trans hhi)).2
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
      nlinarith [sub_pos.mpr hlt]
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr0 hrr
  rw [(hasDerivAt_su2MeanCos hr_hi_pos).deriv, (hasDerivAt_su2MeanCos hr0).deriv] at hanti
  have hub := (su2MeanCos_enclosure hr_hi_pos).2
  have hm_nn : 0 ≤ su2MeanCos r_hi := (su2MeanCos_pos_and_lt_one hr_hi_pos).1.le
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 9 + r_hi ^ 2 := Real.sq_sqrt (by positivity)
  have h1S : 0 < 1 + S := by linarith
  have hU_nn : 0 ≤ r_hi / (1 + S) := by positivity
  have hsq : su2MeanCos r_hi ^ 2 ≤ (r_hi / (1 + S)) ^ 2 := by nlinarith
  have hdiv : 3 * su2MeanCos r_hi / r_hi ≤ 3 * (r_hi / (1 + S)) / r_hi :=
    div_le_div_of_nonneg_right (by linarith) hr_hi_pos.le
  have hid : 1 - 3 * (r_hi / (1 + S)) / r_hi - (r_hi / (1 + S)) ^ 2 = (7 - S) / (1 + S) ^ 2 := by
    field_simp [hr_hi_pos.ne', h1S.ne']
    nlinarith [hS_sq]
  linarith

end SU2MeanConcavity

/-! ## Section 1: Literal `su2Haar` All-Angle `W₁ ≤ 1/4` & `GlauberW1System` Instantiation -/

section LiteralSU2ChordalW1Quarter

/-- 1D `C¹` polynomial mollifier kernel `(15 / 16) (1 - t²)²` supported on `[-1, 1]`. -/
private def bump1 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2 else 0

private def bump1' (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -(15 / 4 : ℝ) * t * (1 - t ^ 2) else 0

private lemma bump1_nonneg (t : ℝ) : 0 ≤ bump1 t := by
  unfold bump1; split_ifs <;> positivity

private lemma bump1_eq_zero_of_gt {t : ℝ} (ht : 1 < |t|) : bump1 t = 0 := by
  unfold bump1; simp [not_le.mpr ht]

private lemma bump1_integral : (∫ t in (-1 : ℝ)..1, bump1 t) = 1 := by
  have hcongr : (∫ t in (-1 : ℝ)..1, bump1 t) = ∫ t in (-1 : ℝ)..1, (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2 := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have habs : |t| ≤ 1 := abs_le.mpr ht
    simp [bump1, habs]
  rw [hcongr]
  have hF : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (15 / 16 : ℝ) * (x - (2 / 3 : ℝ) * x ^ 3 + (1 / 5 : ℝ) * x ^ 5))
        ((15 / 16 : ℝ) * (1 - t ^ 2) ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) ((2 / 3 : ℝ) * (3 * t ^ 2)) t := by
      simpa using ((hasDerivAt_id t).pow 3).const_mul (2 / 3 : ℝ)
    have h5 : HasDerivAt (fun x : ℝ => (1 / 5 : ℝ) * x ^ 5) ((1 / 5 : ℝ) * (5 * t ^ 4)) t := by
      simpa using ((hasDerivAt_id t).pow 5).const_mul (1 / 5 : ℝ)
    convert ((h1.sub h3).add h5).const_mul (15 / 16 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  norm_num

private lemma hasDerivAt_bump1 (t : ℝ) : HasDerivAt bump1 (bump1' t) t := by
  by_cases hlt : |t| < 1
  · have hmem : {x : ℝ | |x| < 1} ∈ 𝓝 t :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have heq : bump1 =ᶠ[𝓝 t] fun x => (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 :=
      Filter.Eventually.mono hmem fun x hx => by unfold bump1; simp [hx.le]
    have hd : HasDerivAt (fun x : ℝ => (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2) (bump1' t) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
        · funext x; simp only [Pi.mul_apply, id_eq]; ring
        · simp only [id_eq]; ring
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub hp using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-(2 * t))) t := by
        convert h1.mul h1 using 1
        · funext x; simp only [Pi.mul_apply]; ring
        · ring
      convert h2.const_mul (15 / 16 : ℝ) using 1
      unfold bump1'; simp [hlt.le]; ring
    exact hd.congr_of_eventuallyEq heq
  · by_cases hgt : 1 < |t|
    · have hmem : {x : ℝ | 1 < |x|} ∈ 𝓝 t :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have heq : bump1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono hmem fun x hx => by unfold bump1; simp [not_le.mpr hx]
      have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (bump1' t) t := by
        unfold bump1'; simp [not_le.mpr hgt]; exact hasDerivAt_const t (0 : ℝ)
      exact hd.congr_of_eventuallyEq heq
    · have habs1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hsq1 : t ^ 2 = 1 := by rw [← sq_abs, habs1]; norm_num
      have hb0 : bump1 t = 0 := by unfold bump1; simp [habs1, hsq1]
      have hb'0 : bump1' t = 0 := by unfold bump1'; simp [habs1, hsq1]
      rw [hb'0, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖h⁻¹ • (bump1 (t + h) - bump1 t)‖ ≤ 9 * |h| := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        rw [hb0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hth : |t + h| ≤ 1
        · unfold bump1; simp only [hth, ↓reduceIte]
          have h1m : 1 - (t + h) ^ 2 = -(h * (2 * t + h)) := by nlinarith [hsq1]
          rw [h1m, neg_sq, mul_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16),
            abs_mul, abs_pow, abs_pow, sq_abs]
          have h2th : |2 * t + h| ≤ 3 := by
            calc |2 * t + h| ≤ |2 * t| + |h| := abs_add_le _ _
              _ = 2 * |t| + |h| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ 3 := by linarith
          have hsq2 : (2 * t + h) ^ 2 ≤ 9 := by
            have h1 : |2 * t + h| ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2th 2
            rw [sq_abs] at h1; linarith
          rw [← sq_abs h, sq_abs (2 * t + h)]
          have hrew : |h|⁻¹ * ((15 / 16 : ℝ) * (|h| ^ 2 * (2 * t + h) ^ 2)) =
              (15 / 16 : ℝ) * (|h|⁻¹ * |h| * |h|) * (2 * t + h) ^ 2 := by ring
          rw [hrew]
          by_cases hh0 : h = 0
          · subst hh0; simp
          · rw [inv_mul_cancel₀ (abs_pos.mpr hh0).ne', one_mul]
            nlinarith [abs_nonneg h]
        · unfold bump1; simp only [hth, ↓reduceIte, abs_zero, mul_zero]; positivity
      refine squeeze_zero_norm' hbd ?_
      have hcont : Continuous (fun h : ℝ => 9 * |h|) := continuous_const.mul continuous_abs
      have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      simpa using h0

private lemma continuous_bump1 : Continuous bump1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bump1 t).continuousAt

private lemma continuous_bump1' : Continuous bump1' := by
  have h1 : Continuous (fun t : ℝ => -(15 / 4 : ℝ) * t * (1 - t ^ 2)) := by fun_prop
  rw [continuous_iff_continuousAt]; intro t
  by_cases hlt : |t| < 1
  · exact (h1.continuousAt).congr (Filter.Eventually.mono
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt) fun x hx => by unfold bump1'; simp [hx.le])
  · by_cases hgt : 1 < |t|
    · exact (continuous_const (y := (0 : ℝ))).continuousAt.congr (Filter.Eventually.mono
        ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun x hx => by
          unfold bump1'; simp [not_le.mpr hx])
    · have habs1 : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hsq1 : t ^ 2 = 1 := by rw [← sq_abs, habs1]; norm_num
      have hval0 : bump1' t = 0 := by unfold bump1'; simp [habs1, hsq1]
      rw [ContinuousAt, hval0, Metric.tendsto_nhds]
      intro ε hε
      have h10 : -(15 / 4 : ℝ) * t * (1 - t ^ 2) = 0 := by rw [hsq1]; ring
      have hev := (Metric.tendsto_nhds.mp (h1.continuousAt (x := t))) ε hε
      dsimp only at hev; rw [h10] at hev
      filter_upwards [hev] with x hx
      unfold bump1'; split_ifs
      · exact hx
      · simpa [Real.dist_eq] using hε

private lemma abs_bump1'_le (t : ℝ) : |bump1' t| ≤ 4 := by
  unfold bump1'; split_ifs with h
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4)]
    have h1 : |t| ≤ 1 := h
    have h2 : |1 - t ^ 2| ≤ 1 := by
      rw [abs_le]; have hsq : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
      constructor <;> nlinarith [sq_nonneg t]
    nlinarith [abs_nonneg t, abs_nonneg (1 - t ^ 2)]
  · norm_num

/-- McShane 1-Lipschitz extension of `f : SU2 → ℝ` to all of `ℝ⁴` (`Fin 4 → ℝ`). -/
private def mcshaneExt (f : SU2 → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  sInf (Set.range fun q : SU2 => f q + Real.sqrt (qnormSq (p - q.1)))

private lemma mcshaneExt_eq_on_su2 {f : SU2 → ℝ} (hf : IsChordalLip1 f) (u : SU2) :
    mcshaneExt f u.1 = f u := by
  unfold mcshaneExt
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun q : SU2 => f q + Real.sqrt (qnormSq (u.1 - q.1))) :=
      ⟨f u, by rintro _ ⟨q, rfl⟩; have := hf u q; unfold su2ChordDist su2ChordSq at this; linarith [le_abs_self (f u - f q)]⟩
    have hle := csInf_le hbdd ⟨u, rfl⟩
    have h0 : Real.sqrt (qnormSq (u.1 - u.1)) = 0 := by simp [qnormSq, qdot]
    linarith
  · exact le_csInf ⟨_, ⟨u, rfl⟩⟩ (by
      rintro _ ⟨q, rfl⟩; have := hf u q; unfold su2ChordDist su2ChordSq at this; linarith [le_abs_self (f u - f q)])

private lemma mcshaneExt_lip1 {f : SU2 → ℝ} (hf : IsChordalLip1 f) (p p' : Fin 4 → ℝ) :
    |mcshaneExt f p - mcshaneExt f p'| ≤ Real.sqrt (qnormSq (p - p')) := by
  have hf_cont : Continuous f := continuous_of_isChordalLip1_sf hf
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hstep : ∀ a b : Fin 4 → ℝ, mcshaneExt f a - mcshaneExt f b ≤ Real.sqrt (qnormSq (a - b)) := fun a b => by
    unfold mcshaneExt
    have hbdd_a : BddBelow (Set.range fun q : SU2 => f q + Real.sqrt (qnormSq (a - q.1))) :=
      ⟨f u0, by
        rintro _ ⟨q, rfl⟩
        have hq : f u0 ≤ f q := hu0 (Set.mem_univ q)
        linarith [Real.sqrt_nonneg (qnormSq (a - q.1))]⟩
    have hle : sInf (Set.range fun q : SU2 => f q + Real.sqrt (qnormSq (a - q.1))) -
        Real.sqrt (qnormSq (a - b)) ≤
        sInf (Set.range fun q : SU2 => f q + Real.sqrt (qnormSq (b - q.1))) := by
      refine le_csInf ⟨_, ⟨1, rfl⟩⟩ ?_
      rintro _ ⟨q, rfl⟩
      have h1 := csInf_le hbdd_a ⟨q, rfl⟩
      have htri : Real.sqrt (qnormSq (a - q.1)) ≤ Real.sqrt (qnormSq (a - b)) + Real.sqrt (qnormSq (b - q.1)) := by
        have heq : a - q.1 = (a - b) + (b - q.1) := by funext k; simp
        rw [heq]; exact qnorm_tri_sf (a - b) (b - q.1)
      linarith
    linarith
  rw [abs_le]
  have hsym : qnormSq (p' - p) = qnormSq (p - p') := by
    have : p' - p = -(p - p') := by funext k; simp
    rw [this, qnormSq_neg_sf]
  have h2 := hstep p' p; rw [hsym] at h2
  exact ⟨by linarith, hstep p p'⟩

private lemma continuous_mcshaneExt {f : SU2 → ℝ} (hf : IsChordalLip1 f) : Continuous (mcshaneExt f) := by
  rw [Metric.continuous_iff]; intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
  rw [Real.dist_eq]
  have hd : Real.sqrt (qnormSq (q - p)) ≤ 2 * dist q p := by
    unfold qnormSq qdot; rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have hsq : ∀ k : Fin 4, (q k - p k) ^ 2 ≤ dist q p ^ 2 := fun k => by
      have h1 : |q k - p k| ≤ dist q p := by simpa [Real.dist_eq] using dist_le_pi_dist q p k
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2; have h3 := hsq 3
    simp only [Pi.sub_apply]; nlinarith
  exact (mcshaneExt_lip1 hf q p).trans_lt (by linarith)

/-- Single-coordinate 1D convolution operator along coordinate `k : Fin 4`. -/
private def convCoord (k : Fin 4) (σ : ℝ) (g : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, g (Function.update p k (p k - σ * y)) * bump1 y

/-- Single-coordinate 1D derivative convolution operator along coordinate `k : Fin 4`. -/
private def convCoordDeriv (k : Fin 4) (σ : ℝ) (g : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (1 / σ) * ∫ y in (-1 : ℝ)..1, g (Function.update p k (p k - σ * y)) * bump1' y

private lemma continuous_update_shift (k : Fin 4) (σ : ℝ) :
    Continuous (fun q : (Fin 4 → ℝ) × ℝ => Function.update q.1 k (q.1 k - σ * q.2)) :=
  continuous_pi fun j => by
    by_cases hj : j = k
    · subst hj
      have hrew : (fun q : (Fin 4 → ℝ) × ℝ => Function.update q.1 j (q.1 j - σ * q.2) j) =
          fun q => q.1 j - σ * q.2 := funext fun q => by simp
      rw [hrew]
      exact ((continuous_apply j).comp continuous_fst).sub (continuous_const.mul continuous_snd)
    · have hrew : (fun q : (Fin 4 → ℝ) × ℝ => Function.update q.1 k (q.1 k - σ * q.2) j) =
          fun q => q.1 j := funext fun q => by simp [Function.update, hj]
      rw [hrew]
      exact (continuous_apply j).comp continuous_fst

private lemma continuous_convCoord (k : Fin 4) (σ : ℝ) {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (convCoord k σ g) :=
  cont_int_param (-1) 1 _ ((hg.comp (continuous_update_shift k σ)).mul (continuous_bump1.comp continuous_snd))

private lemma continuous_convCoordDeriv (k : Fin 4) (σ : ℝ) {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (convCoordDeriv k σ g) :=
  continuous_const.mul (cont_int_param (-1) 1 _ ((hg.comp (continuous_update_shift k σ)).mul (continuous_bump1'.comp continuous_snd)))

private lemma convCoord_lip1 (k : Fin 4) (σ : ℝ) {g : (Fin 4 → ℝ) → ℝ}
    (hg : Continuous g) (hglip : ∀ a b, |g a - g b| ≤ Real.sqrt (qnormSq (a - b)))
    (p q : Fin 4 → ℝ) :
    |convCoord k σ g p - convCoord k σ g q| ≤ Real.sqrt (qnormSq (p - q)) := by
  unfold convCoord
  have hc1 : Continuous (fun y : ℝ => g (Function.update p k (p k - σ * y)) * bump1 y) :=
    (hg.comp ((continuous_update_shift k σ).comp ((continuous_const (y := p)).prodMk continuous_id))).mul continuous_bump1
  have hc2 : Continuous (fun y : ℝ => g (Function.update q k (q k - σ * y)) * bump1 y) :=
    (hg.comp ((continuous_update_shift k σ).comp ((continuous_const (y := q)).prodMk continuous_id))).mul continuous_bump1
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hcongr : (∫ y in (-1 : ℝ)..1,
      (g (Function.update p k (p k - σ * y)) * bump1 y - g (Function.update q k (q k - σ * y)) * bump1 y)) =
      ∫ y in (-1 : ℝ)..1, (g (Function.update p k (p k - σ * y)) - g (Function.update q k (q k - σ * y))) * bump1 y :=
    intervalIntegral.integral_congr fun y _ => by ring
  rw [hcongr]
  calc |∫ y in (-1 : ℝ)..1, (g (Function.update p k (p k - σ * y)) - g (Function.update q k (q k - σ * y))) * bump1 y|
      ≤ ∫ y in (-1 : ℝ)..1, |(g (Function.update p k (p k - σ * y)) - g (Function.update q k (q k - σ * y))) * bump1 y| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)
    _ ≤ ∫ y in (-1 : ℝ)..1, Real.sqrt (qnormSq (p - q)) * bump1 y :=
        intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
          ((((hg.comp ((continuous_update_shift k σ).comp ((continuous_const (y := p)).prodMk continuous_id))).sub
            (hg.comp ((continuous_update_shift k σ).comp ((continuous_const (y := q)).prodMk continuous_id)))).mul continuous_bump1).abs.intervalIntegrable _ _)
          ((continuous_const.mul continuous_bump1).intervalIntegrable _ _) fun y _ => by
            rw [abs_mul, abs_of_nonneg (bump1_nonneg y)]
            refine mul_le_mul_of_nonneg_right ?_ (bump1_nonneg y)
            have hdiff : Function.update p k (p k - σ * y) - Function.update q k (q k - σ * y) = p - q := by
              funext j; by_cases hj : j = k
              · subst hj; simp
              · simp [Function.update, hj]
            simpa [hdiff] using hglip (Function.update p k (p k - σ * y)) (Function.update q k (q k - σ * y))
    _ = Real.sqrt (qnormSq (p - q)) := by rw [intervalIntegral.integral_const_mul, bump1_integral, mul_one]

private lemma convCoord_approx (k : Fin 4) {σ : ℝ} (hσ : 0 < σ) {g : (Fin 4 → ℝ) → ℝ}
    (hg : Continuous g) (hglip : ∀ a b, |g a - g b| ≤ Real.sqrt (qnormSq (a - b))) (p : Fin 4 → ℝ) :
    |convCoord k σ g p - g p| ≤ σ := by
  unfold convCoord
  have hgp : g p = ∫ y in (-1 : ℝ)..1, g p * bump1 y := by rw [intervalIntegral.integral_const_mul, bump1_integral, mul_one]
  conv_lhs => arg 1; rhs; rw [hgp]
  have hc1 : Continuous (fun y : ℝ => g (Function.update p k (p k - σ * y)) * bump1 y) :=
    (hg.comp ((continuous_update_shift k σ).comp ((continuous_const (y := p)).prodMk continuous_id))).mul continuous_bump1
  have hc2 : Continuous (fun y : ℝ => g p * bump1 y) := continuous_const.mul continuous_bump1
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hcongr : (∫ y in (-1 : ℝ)..1, (g (Function.update p k (p k - σ * y)) * bump1 y - g p * bump1 y)) =
      ∫ y in (-1 : ℝ)..1, (g (Function.update p k (p k - σ * y)) - g p) * bump1 y :=
    intervalIntegral.integral_congr fun y _ => by ring
  rw [hcongr]
  calc |∫ y in (-1 : ℝ)..1, (g (Function.update p k (p k - σ * y)) - g p) * bump1 y|
      ≤ ∫ y in (-1 : ℝ)..1, |(g (Function.update p k (p k - σ * y)) - g p) * bump1 y| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)
    _ ≤ ∫ y in (-1 : ℝ)..1, σ * bump1 y :=
        intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
          ((((hg.comp ((continuous_update_shift k σ).comp ((continuous_const (y := p)).prodMk continuous_id))).sub continuous_const).mul
            continuous_bump1).abs.intervalIntegrable _ _)
          ((continuous_const.mul continuous_bump1).intervalIntegrable _ _) fun y hy => by
            rw [abs_mul, abs_of_nonneg (bump1_nonneg y)]
            refine mul_le_mul_of_nonneg_right ?_ (bump1_nonneg y)
            refine (hglip _ _).trans ?_
            rw [Real.sqrt_le_iff]; refine ⟨hσ.le, ?_⟩
            have hsq : qnormSq (Function.update p k (p k - σ * y) - p) = (σ * y) ^ 2 := by
              unfold qnormSq qdot; simp only [Pi.sub_apply]; fin_cases k <;> simp <;> ring
            have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
            rw [hsq, mul_pow]; nlinarith [sq_nonneg σ]
    _ = σ := by rw [intervalIntegral.integral_const_mul, bump1_integral, mul_one]

/-- 1D convolution derivative lemma: for any continuous `g : ℝ → ℝ` and `σ > 0`,
`x ↦ ∫ y in (-1)..1, g (x - σ y) * bump1 y` has derivative `(1/σ) ∫ y in (-1)..1, g (x - σ y) * bump1' y`. -/
private lemma hasDerivAt_conv1_bump1 {g : ℝ → ℝ} (hg : Continuous g) {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ y in (-1 : ℝ)..1, g (x - σ * y) * bump1 y)
      ((1 / σ) * ∫ y in (-1 : ℝ)..1, g (x₀ - σ * y) * bump1' y) x₀ := by
  let a : ℝ := x₀ - 2 * σ
  let b : ℝ := x₀ + 2 * σ
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hrew : ∀ x ∈ Metric.ball x₀ σ,
      (∫ y in (-1 : ℝ)..1, g (x - σ * y) * bump1 y) =
      (1 / σ) * ∫ z in a..b, g z * bump1 ((x - z) / σ) := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (-1 : ℝ)) (b := 1)
      (g := fun z : ℝ => g z * bump1 ((x - z) / σ))
      (f := fun y : ℝ => x - σ * y) (f' := fun _ => -σ)
      (fun y _ => by
        have h1 : HasDerivAt (fun t : ℝ => σ * t) σ y := by simpa using (hasDerivAt_id y).const_mul σ
        simpa using h1.const_sub x)
      continuousOn_const
      (hg.mul (continuous_bump1.comp ((continuous_const.sub continuous_id).div_const σ)))
    simp only [Function.comp_def] at hcomp
    have hlhs : (∫ y in (-1 : ℝ)..1, g (x - σ * y) * bump1 ((x - (x - σ * y)) / σ) * -σ) =
        (-σ) * ∫ y in (-1 : ℝ)..1, g (x - σ * y) * bump1 y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have harg : (x - (x - σ * y)) / σ = y := by field_simp [hσ.ne']; ring
      rw [harg]; ring
    rw [hlhs, show x - σ * (-1) = x + σ by ring, show x - σ * 1 = x - σ by ring,
      intervalIntegral.integral_symm (x - σ) (x + σ)] at hcomp
    have hcont_z : Continuous (fun z : ℝ => g z * bump1 ((x - z) / σ)) :=
      hg.mul (continuous_bump1.comp ((continuous_const.sub continuous_id).div_const σ))
    have hzero_left : ∫ z in a..(x - σ), g z * bump1 ((x - z) / σ) = 0 := by
      have hle : a ≤ x - σ := by dsimp only [a]; linarith [(abs_lt.mp hx).1]
      have hcongr : ∫ z in a..(x - σ), g z * bump1 ((x - z) / σ) = ∫ _z in a..(x - σ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_iff.mpr (show volume {z : ℝ | ¬ (z ≠ x - σ)} = 0 by simp)] with z hz hmem
        rw [uIoc_of_le hle] at hmem
        have hlt : z < x - σ := lt_of_le_of_ne hmem.2 hz
        have hgt : 1 < |(x - z) / σ| := by
          rw [abs_of_pos (div_pos (by linarith) hσ), one_lt_div hσ]; linarith
        simp [bump1_eq_zero_of_gt hgt]
      rw [hcongr]; simp
    have hzero_right : ∫ z in (x + σ)..b, g z * bump1 ((x - z) / σ) = 0 := by
      have hle : x + σ ≤ b := by dsimp only [b]; linarith [(abs_lt.mp hx).2]
      have hcongr : ∫ z in (x + σ)..b, g z * bump1 ((x - z) / σ) = ∫ _z in (x + σ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_iff.mpr (show volume {z : ℝ | ¬ (z ≠ x + σ)} = 0 by simp)] with z hz hmem
        rw [uIoc_of_le hle] at hmem
        have hlt : x + σ < z := hmem.1
        have hgt : 1 < |(x - z) / σ| := by
          rw [abs_div, abs_of_pos hσ, one_lt_div hσ, abs_of_neg (by linarith)]; linarith
        simp [bump1_eq_zero_of_gt hgt]
      rw [hcongr]; simp
    have hsplit : (∫ z in a..b, g z * bump1 ((x - z) / σ)) =
        (∫ z in a..(x - σ), g z * bump1 ((x - z) / σ)) +
        (∫ z in (x - σ)..(x + σ), g z * bump1 ((x - z) / σ)) +
        (∫ z in (x + σ)..b, g z * bump1 ((x - z) / σ)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont_z.intervalIntegrable _ _) (hcont_z.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hcont_z.intervalIntegrable _ _) (hcont_z.intervalIntegrable _ _)]
    rw [hzero_left, hzero_right, zero_add, add_zero] at hsplit
    rw [hsplit]
    have hmul : σ * ∫ y in (-1 : ℝ)..1, g (x - σ * y) * bump1 y =
        ∫ z in (x - σ)..(x + σ), g z * bump1 ((x - z) / σ) := by linarith [hcomp]
    field_simp [hσ.ne']; linarith
  obtain ⟨zM, _, hzM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg.abs.continuousOn
  set Kg : ℝ := |g zM|
  have hdiff_ab : HasDerivAt (fun x : ℝ => ∫ z in a..b, g z * bump1 ((x - z) / σ))
      (∫ z in a..b, g z * (bump1' ((x₀ - z) / σ) * (1 / σ))) x₀ := by
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x₀ hσ)
      (F := fun x z => g z * bump1 ((x - z) / σ))
      (F' := fun x z => g z * (bump1' ((x - z) / σ) * (1 / σ)))
      (bound := fun _ => Kg * (4 * (1 / σ)))
      (Eventually.of_forall fun x =>
        (hg.mul (continuous_bump1.comp ((continuous_const.sub continuous_id).div_const σ))).aestronglyMeasurable)
      ((hg.mul (continuous_bump1.comp ((continuous_const.sub continuous_id).div_const σ))).intervalIntegrable _ _)
      (hg.mul ((continuous_bump1'.comp ((continuous_const.sub continuous_id).div_const σ)).mul continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z hz x _ => by
        rw [uIoc_of_le hab] at hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hσ)]
        exact mul_le_mul (hzM ⟨hz.1.le, hz.2⟩)
          (mul_le_mul_of_nonneg_right (abs_bump1'_le _) (one_div_pos.mpr hσ).le) (by positivity) (abs_nonneg _))
      intervalIntegrable_const
      (Eventually.of_forall fun z _ x _ => by
        have hlin : HasDerivAt (fun t : ℝ => (t - z) / σ) (1 / σ) x := by
          simpa using ((hasDerivAt_id x).sub_const z).div_const σ
        exact ((hasDerivAt_bump1 ((x - z) / σ)).comp x hlin).const_mul (g z))).2
  have hback : (1 / σ) * (∫ z in a..b, g z * (bump1' ((x₀ - z) / σ) * (1 / σ))) =
      (1 / σ) * ∫ y in (-1 : ℝ)..1, g (x₀ - σ * y) * bump1' y := by
    congr 1
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (-1 : ℝ)) (b := 1)
      (g := fun z : ℝ => g z * (bump1' ((x₀ - z) / σ) * (1 / σ)))
      (f := fun y : ℝ => x₀ - σ * y) (f' := fun _ => -σ)
      (fun y _ => by
        have h1 : HasDerivAt (fun t : ℝ => σ * t) σ y := by simpa using (hasDerivAt_id y).const_mul σ
        simpa using h1.const_sub x₀)
      continuousOn_const
      (hg.mul ((continuous_bump1'.comp ((continuous_const.sub continuous_id).div_const σ)).mul continuous_const))
    simp only [Function.comp_def] at hcomp
    have hlhs : (∫ y in (-1 : ℝ)..1, g (x₀ - σ * y) * (bump1' ((x₀ - (x₀ - σ * y)) / σ) * (1 / σ)) * -σ) =
        -(∫ y in (-1 : ℝ)..1, g (x₀ - σ * y) * bump1' y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have harg : (x₀ - (x₀ - σ * y)) / σ = y := by field_simp [hσ.ne']; ring
      rw [harg]; field_simp [hσ.ne']
    rw [hlhs, show x₀ - σ * (-1) = x₀ + σ by ring, show x₀ - σ * 1 = x₀ - σ by ring,
      intervalIntegral.integral_symm (x₀ - σ) (x₀ + σ)] at hcomp
    have hcont_z : Continuous (fun z : ℝ => g z * (bump1' ((x₀ - z) / σ) * (1 / σ))) :=
      hg.mul ((continuous_bump1'.comp ((continuous_const.sub continuous_id).div_const σ)).mul continuous_const)
    have hzero_left : ∫ z in a..(x₀ - σ), g z * (bump1' ((x₀ - z) / σ) * (1 / σ)) = 0 := by
      have hle : a ≤ x₀ - σ := by dsimp only [a]; linarith
      have hcongr : ∫ z in a..(x₀ - σ), g z * (bump1' ((x₀ - z) / σ) * (1 / σ)) = ∫ _z in a..(x₀ - σ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_iff.mpr (show volume {z : ℝ | ¬ (z ≠ x₀ - σ)} = 0 by simp)] with z hz hmem
        rw [uIoc_of_le hle] at hmem
        have hlt : z < x₀ - σ := lt_of_le_of_ne hmem.2 hz
        have hgt : 1 < |(x₀ - z) / σ| := by
          rw [abs_of_pos (div_pos (by linarith) hσ), one_lt_div hσ]; linarith
        simp [bump1', not_le.mpr hgt]
      rw [hcongr]; simp
    have hzero_right : ∫ z in (x₀ + σ)..b, g z * (bump1' ((x₀ - z) / σ) * (1 / σ)) = 0 := by
      have hle : x₀ + σ ≤ b := by dsimp only [b]; linarith
      have hcongr : ∫ z in (x₀ + σ)..b, g z * (bump1' ((x₀ - z) / σ) * (1 / σ)) = ∫ _z in (x₀ + σ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_iff.mpr (show volume {z : ℝ | ¬ (z ≠ x₀ + σ)} = 0 by simp)] with z hz hmem
        rw [uIoc_of_le hle] at hmem
        have hlt : x₀ + σ < z := hmem.1
        have hgt : 1 < |(x₀ - z) / σ| := by
          rw [abs_div, abs_of_pos hσ, one_lt_div hσ, abs_of_neg (by linarith)]; linarith
        simp [bump1', not_le.mpr hgt]
      rw [hcongr]; simp
    have hsplit : (∫ z in a..b, g z * (bump1' ((x₀ - z) / σ) * (1 / σ))) =
        (∫ z in a..(x₀ - σ), g z * (bump1' ((x₀ - z) / σ) * (1 / σ))) +
        (∫ z in (x₀ - σ)..(x₀ + σ), g z * (bump1' ((x₀ - z) / σ) * (1 / σ))) +
        (∫ z in (x₀ + σ)..b, g z * (bump1' ((x₀ - z) / σ) * (1 / σ))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont_z.intervalIntegrable _ _) (hcont_z.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hcont_z.intervalIntegrable _ _) (hcont_z.intervalIntegrable _ _)]
    rw [hzero_left, hzero_right, zero_add, add_zero] at hsplit
    linarith [hcomp, hsplit]
  have htotal := (hdiff_ab.const_mul (1 / σ)).congr_of_eventuallyEq
    (Filter.Eventually.mono (Metric.ball_mem_nhds x₀ hσ) hrew)
  rwa [hback] at htotal

private lemma diff_param_int_sf (a b : ℝ) (hab : a ≤ b)
    (F F' : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ x y, HasDerivAt (fun t => F t y) (F' x y) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ y in a..b, F x y) (∫ y in a..b, F' x₀ y) x₀ := by
  have hcomp_rect : IsCompact ((Icc (x₀ - 1) (x₀ + 1)) ×ˢ (Icc a b)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨pM, _, hpM⟩ := hcomp_rect.exists_isMaxOn
    ((nonempty_Icc.mpr (by linarith : x₀ - 1 ≤ x₀ + 1)).prod (nonempty_Icc.mpr hab))
    (hF'.abs.continuousOn)
  set B : ℝ := |F' pM.1 pM.2|
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ one_pos)
    (bound := fun _ => B)
    (Eventually.of_forall fun x => (hF.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp ((continuous_const (y := x₀)).prodMk continuous_id)).intervalIntegrable _ _)
    (hF'.comp ((continuous_const (y := x₀)).prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y hy x hx => by
      rw [uIoc_of_le hab] at hy
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hx_mem : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
        have := abs_lt.mp hx; exact ⟨by linarith, by linarith⟩
      exact hpM (show (x, y) ∈ Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc a b from ⟨hx_mem, ⟨hy.1.le, hy.2⟩⟩))
    intervalIntegrable_const
    (Eventually.of_forall fun y _ x _ => hd x y)).2

private lemma convCoord_hasDerivAt_self (k : Fin 4) {σ : ℝ} (hσ : 0 < σ)
    {g : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) (p : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => convCoord k σ g (Function.update p k t))
      (convCoordDeriv k σ g p) (p k) := by
  let g1 : ℝ → ℝ := fun z => g (Function.update p k z)
  have hg1 : Continuous g1 := hg.comp (continuous_pi fun j => by
    by_cases hj : j = k
    · subst hj; simpa [Function.update] using continuous_id'
    · simpa [Function.update, hj] using continuous_const)
  have hfun : (fun t : ℝ => convCoord k σ g (Function.update p k t)) =
      fun t => ∫ y in (-1 : ℝ)..1, g1 (t - σ * y) * bump1 y := by
    funext t; unfold convCoord g1; simp
  rw [hfun]
  simpa [convCoordDeriv, g1] using hasDerivAt_conv1_bump1 hg1 hσ (p k)

private lemma convCoord_hasDerivAt_other {j k : Fin 4} (hjk : j ≠ k) {σ : ℝ}
    {g g' : (Fin 4 → ℝ) → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ q : Fin 4 → ℝ, HasDerivAt (fun t => g (Function.update q j t)) (g' q) (q j))
    (p : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => convCoord k σ g (Function.update p j t))
      (convCoord k σ g' p) (p j) := by
  let F : ℝ → ℝ → ℝ := fun t y => g (Function.update (Function.update p j t) k (p k - σ * y)) * bump1 y
  let F' : ℝ → ℝ → ℝ := fun t y => g' (Function.update (Function.update p j t) k (p k - σ * y)) * bump1 y
  have hupd_cont : Continuous (fun q : ℝ × ℝ => Function.update (Function.update p j q.1) k (p k - σ * q.2)) :=
    continuous_pi fun i => by
      by_cases hik : i = k
      · subst hik
        have hrew : (fun q : ℝ × ℝ => Function.update (Function.update p j q.1) i (p i - σ * q.2) i) =
            fun q => p i - σ * q.2 := funext fun q => by simp
        rw [hrew]; exact continuous_const.sub (continuous_const.mul continuous_snd)
      · by_cases hij : i = j
        · subst hij
          have hrew : (fun q : ℝ × ℝ => Function.update (Function.update p i q.1) k (p k - σ * q.2) i) =
              fun q => q.1 := funext fun q => by simp [Function.update, hik]
          rw [hrew]; exact continuous_fst
        · have hrew : (fun q : ℝ × ℝ => Function.update (Function.update p j q.1) k (p k - σ * q.2) i) =
              fun _ => p i := funext fun q => by simp [Function.update, hik, hij]
          rw [hrew]; exact continuous_const
  have hfun : (fun t : ℝ => convCoord k σ g (Function.update p j t)) = fun t => ∫ y in (-1 : ℝ)..1, F t y := by
    funext t; unfold convCoord F; simp [Function.update, hjk.symm]
  have hval : (∫ y in (-1 : ℝ)..1, F' (p j) y) = convCoord k σ g' p := by
    unfold convCoord F'; simp
  rw [hfun, ← hval]
  refine diff_param_int_sf (-1) 1 (by norm_num) F F'
    ((hg.comp hupd_cont).mul (continuous_bump1.comp continuous_snd))
    ((hg'.comp hupd_cont).mul (continuous_bump1.comp continuous_snd)) (fun x y => ?_) (p j)
  let q : Fin 4 → ℝ := Function.update (Function.update p j x) k (p k - σ * y)
  have hqj : q j = x := by dsimp only [q]; simp [Function.update, hjk]
  have hupd_eq : (fun t => F t y) = fun t => g (Function.update q j t) * bump1 y := by
    funext t; dsimp only [F, q]; congr 2; funext i
    by_cases hik : i = k
    · subst hik; simp [Function.update, hjk.symm]
    · by_cases hij : i = j
      · subst hij; simp [Function.update, hik]
      · simp [Function.update, hik, hij]
  rw [hupd_eq]
  have hdq := (hd q).mul_const (bump1 y)
  rwa [hqj] at hdq

/-- Iterated 4D polynomial-bump mollification `molli4 f σ` and its exact partial derivatives. -/
private def molli4 (f : SU2 → ℝ) (σ : ℝ) : (Fin 4 → ℝ) → ℝ :=
  convCoord 0 σ (convCoord 1 σ (convCoord 2 σ (convCoord 3 σ (mcshaneExt f))))

private def molli4Deriv (f : SU2 → ℝ) (σ : ℝ) (k : Fin 4) : (Fin 4 → ℝ) → ℝ :=
  match k with
  | 0 => convCoordDeriv 0 σ (convCoord 1 σ (convCoord 2 σ (convCoord 3 σ (mcshaneExt f))))
  | 1 => convCoord 0 σ (convCoordDeriv 1 σ (convCoord 2 σ (convCoord 3 σ (mcshaneExt f))))
  | 2 => convCoord 0 σ (convCoord 1 σ (convCoordDeriv 2 σ (convCoord 3 σ (mcshaneExt f))))
  | 3 => convCoord 0 σ (convCoord 1 σ (convCoord 2 σ (convCoordDeriv 3 σ (mcshaneExt f))))

private lemma continuous_molli4 {f : SU2 → ℝ} (hf : IsChordalLip1 f) (σ : ℝ) :
    Continuous (molli4 f σ) :=
  continuous_convCoord 0 σ (continuous_convCoord 1 σ (continuous_convCoord 2 σ
    (continuous_convCoord 3 σ (continuous_mcshaneExt hf))))

private lemma continuous_molli4Deriv {f : SU2 → ℝ} (hf : IsChordalLip1 f) (σ : ℝ) (k : Fin 4) :
    Continuous (molli4Deriv f σ k) := by
  have hm := continuous_mcshaneExt hf
  fin_cases k
  · exact continuous_convCoordDeriv 0 σ (continuous_convCoord 1 σ (continuous_convCoord 2 σ (continuous_convCoord 3 σ hm)))
  · exact continuous_convCoord 0 σ (continuous_convCoordDeriv 1 σ (continuous_convCoord 2 σ (continuous_convCoord 3 σ hm)))
  · exact continuous_convCoord 0 σ (continuous_convCoord 1 σ (continuous_convCoordDeriv 2 σ (continuous_convCoord 3 σ hm)))
  · exact continuous_convCoord 0 σ (continuous_convCoord 1 σ (continuous_convCoord 2 σ (continuous_convCoordDeriv 3 σ hm)))

private lemma molli4_lip1 {f : SU2 → ℝ} (hf : IsChordalLip1 f) (σ : ℝ) (p q : Fin 4 → ℝ) :
    |molli4 f σ p - molli4 f σ q| ≤ Real.sqrt (qnormSq (p - q)) := by
  have h0c := continuous_mcshaneExt hf
  have h0l := mcshaneExt_lip1 hf
  have h3c := continuous_convCoord 3 σ h0c
  have h3l := convCoord_lip1 3 σ h0c h0l
  have h2c := continuous_convCoord 2 σ h3c
  have h2l := convCoord_lip1 2 σ h3c h3l
  have h1c := continuous_convCoord 1 σ h2c
  have h1l := convCoord_lip1 1 σ h2c h2l
  exact convCoord_lip1 0 σ h1c h1l p q

private lemma molli4_approx {f : SU2 → ℝ} (hf : IsChordalLip1 f) {σ : ℝ} (hσ : 0 < σ) (u : SU2) :
    |molli4 f σ u.1 - f u| ≤ 4 * σ := by
  have h0c := continuous_mcshaneExt hf; have h0l := mcshaneExt_lip1 hf
  have h3c := continuous_convCoord 3 σ h0c; have h3l := convCoord_lip1 3 σ h0c h0l
  have h2c := continuous_convCoord 2 σ h3c; have h2l := convCoord_lip1 2 σ h3c h3l
  have h1c := continuous_convCoord 1 σ h2c; have h1l := convCoord_lip1 1 σ h2c h2l
  have a0 := convCoord_approx 0 hσ h1c h1l u.1
  have a1 := convCoord_approx 1 hσ h2c h2l u.1
  have a2 := convCoord_approx 2 hσ h3c h3l u.1
  have a3 := convCoord_approx 3 hσ h0c h0l u.1
  rw [← mcshaneExt_eq_on_su2 hf u]
  unfold molli4
  have htri : ∀ x y z w v : ℝ, |x - v| ≤ |x - y| + |y - z| + |z - w| + |w - v| := fun x y z w v => by
    have h1 := abs_sub_le x y v; have h2 := abs_sub_le y z v; have h3 := abs_sub_le z w v; linarith
  linarith [htri (convCoord 0 σ (convCoord 1 σ (convCoord 2 σ (convCoord 3 σ (mcshaneExt f)))) u.1)
    (convCoord 1 σ (convCoord 2 σ (convCoord 3 σ (mcshaneExt f))) u.1)
    (convCoord 2 σ (convCoord 3 σ (mcshaneExt f)) u.1)
    (convCoord 3 σ (mcshaneExt f) u.1) (mcshaneExt f u.1)]

private lemma hasDerivAt_molli4_coord {f : SU2 → ℝ} (hf : IsChordalLip1 f) {σ : ℝ} (hσ : 0 < σ)
    (p : Fin 4 → ℝ) (k : Fin 4) :
    HasDerivAt (fun t : ℝ => molli4 f σ (Function.update p k t)) (molli4Deriv f σ k p) (p k) := by
  have h0 := continuous_mcshaneExt hf
  have h3 := continuous_convCoord 3 σ h0
  have h2 := continuous_convCoord 2 σ h3
  have h1 := continuous_convCoord 1 σ h2
  fin_cases k
  · exact convCoord_hasDerivAt_self 0 hσ h1 p
  · exact convCoord_hasDerivAt_other (by decide : (1 : Fin 4) ≠ 0) h1 (continuous_convCoordDeriv 1 σ h2)
      (fun q => convCoord_hasDerivAt_self 1 hσ h2 q) p
  · exact convCoord_hasDerivAt_other (by decide : (2 : Fin 4) ≠ 0) h1
      (continuous_convCoord 1 σ (continuous_convCoordDeriv 2 σ h3))
      (fun q => convCoord_hasDerivAt_other (by decide : (2 : Fin 4) ≠ 1) h2 (continuous_convCoordDeriv 2 σ h3)
        (fun q' => convCoord_hasDerivAt_self 2 hσ h3 q') q) p
  · exact convCoord_hasDerivAt_other (by decide : (3 : Fin 4) ≠ 0) h1
      (continuous_convCoord 1 σ (continuous_convCoord 2 σ (continuous_convCoordDeriv 3 σ h0)))
      (fun q => convCoord_hasDerivAt_other (by decide : (3 : Fin 4) ≠ 1) h2
        (continuous_convCoord 2 σ (continuous_convCoordDeriv 3 σ h0))
        (fun q' => convCoord_hasDerivAt_other (by decide : (3 : Fin 4) ≠ 2) h3 (continuous_convCoordDeriv 3 σ h0)
          (fun q'' => convCoord_hasDerivAt_self 3 hσ h0 q'') q') q) p

private lemma hasDerivAt_molli4_comp {f : SU2 → ℝ} (hf : IsChordalLip1 f) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t₀ : ℝ}
    (hγ_cont : ∀ k, Continuous (fun s => γ s k))
    (hγ : ∀ k, HasDerivAt (fun s => γ s k) (v k) t₀) :
    HasDerivAt (fun s => molli4 f σ (γ s))
      (∑ k : Fin 4, molli4Deriv f σ k (γ t₀) * v k) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let p0 : Fin 4 → ℝ := γ t₀
  let q0 : ℝ → Fin 4 → ℝ := fun h => ![γ (t₀ + h) 0, p0 1, p0 2, p0 3]
  let q1 : ℝ → Fin 4 → ℝ := fun h => ![γ (t₀ + h) 0, γ (t₀ + h) 1, p0 2, p0 3]
  let q2 : ℝ → Fin 4 → ℝ := fun h => ![γ (t₀ + h) 0, γ (t₀ + h) 1, γ (t₀ + h) 2, p0 3]
  have hslice_d : ∀ (a : Fin 4 → ℝ) (k : Fin 4) (t : ℝ),
      HasDerivAt (fun s => molli4 f σ (Function.update a k s))
        (molli4Deriv f σ k (Function.update a k t)) t := fun a k t => by
    have hd := hasDerivAt_molli4_coord hf hσ (Function.update a k t) k
    simp only [Function.update_self] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
  have hstep : ∀ (k : Fin 4) (a : ℝ → Fin 4 → ℝ),
      Continuous a → a 0 = p0 → (∀ h, a h k = p0 k) →
      Tendsto (fun h : ℝ => h⁻¹ * (molli4 f σ (Function.update (a h) k (γ (t₀ + h) k)) - molli4 f σ (a h)))
        (𝓝[≠] 0) (nhds (molli4Deriv f σ k p0 * v k)) := by
    intro k a ha ha0 hak
    have hd_γ : Tendsto (fun h : ℝ => h⁻¹ * (γ (t₀ + h) k - p0 k)) (𝓝[≠] 0) (nhds (v k)) := by
      simpa [smul_eq_mul, p0] using hasDerivAt_iff_tendsto_slope_zero.mp (hγ k)
    have hex_c : ∀ h : ℝ, ∃ c : ℝ, c ∈ uIcc (p0 k) (γ (t₀ + h) k) ∧
        molli4 f σ (Function.update (a h) k (γ (t₀ + h) k)) - molli4 f σ (a h) =
          molli4Deriv f σ k (Function.update (a h) k c) * (γ (t₀ + h) k - p0 k) := by
      intro h
      have hbase : Function.update (a h) k (p0 k) = a h := by
        funext j; by_cases hj : j = k
        · subst hj; simp [hak h]
        · simp [Function.update, hj]
      by_cases heq : γ (t₀ + h) k = p0 k
      · exact ⟨p0 k, left_mem_uIcc, by rw [heq, hbase]; simp⟩
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
            (fun t => molli4 f σ (Function.update (a h) k t))
            (fun t => molli4Deriv f σ k (Function.update (a h) k t)) hlt
            (fun t _ => (hslice_d (a h) k t).continuousAt.continuousWithinAt)
            (fun t _ => hslice_d (a h) k t)
          rw [hbase, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
          exact ⟨c, mem_uIcc.mpr (Or.inr ⟨hc.1.le, hc.2.le⟩), by linarith⟩
        · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
            (fun t => molli4 f σ (Function.update (a h) k t))
            (fun t => molli4Deriv f σ k (Function.update (a h) k t)) hgt
            (fun t _ => (hslice_d (a h) k t).continuousAt.continuousWithinAt)
            (fun t _ => hslice_d (a h) k t)
          rw [hbase, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hceq
          exact ⟨c, mem_uIcc.mpr (Or.inl ⟨hc.1.le, hc.2.le⟩), by linarith⟩
    choose c hc_mem hc_eq using hex_c
    have hc_tend : Tendsto (fun h : ℝ => Function.update (a h) k (c h)) (𝓝[≠] 0) (nhds p0) := by
      rw [tendsto_pi_nhds]; intro j
      by_cases hj : j = k
      · subst hj
        have hγ_tend : Tendsto (fun h : ℝ => γ (t₀ + h) j) (𝓝[≠] 0) (nhds (p0 j)) := by
          have h1 : ContinuousAt (fun h : ℝ => γ (t₀ + h) j) 0 :=
            ((hγ_cont j).comp ((continuous_const (y := t₀)).add continuous_id)).continuousAt
          simpa [p0] using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
        have hc_dist : ∀ h, |c h - p0 j| ≤ |γ (t₀ + h) j - p0 j| := fun h => by
          have hm' := hc_mem h
          rcases le_total (p0 j) (γ (t₀ + h) j) with hle | hge
          · rw [uIcc_of_le hle] at hm'
            rw [abs_of_nonneg (sub_nonneg.mpr hm'.1), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [hm'.2]
          · rw [uIcc_of_ge hge] at hm'
            rw [abs_of_nonpos (sub_nonpos.mpr hm'.2), abs_of_nonpos (sub_nonpos.mpr hge)]; linarith [hm'.1]
        rw [Metric.tendsto_nhds] at hγ_tend ⊢
        intro ε hε
        filter_upwards [hγ_tend ε hε] with h hh
        simp only [Function.update_self, Real.dist_eq] at hh ⊢
        exact (hc_dist h).trans_lt hh
      · simp only [Function.update_of_ne hj]
        have h1 : ContinuousAt (fun h : ℝ => a h j) 0 := ((continuous_apply j).comp ha).continuousAt
        have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
        rwa [ha0] at h2
    have hd_tend : Tendsto (fun h : ℝ => molli4Deriv f σ k (Function.update (a h) k (c h)))
        (𝓝[≠] 0) (nhds (molli4Deriv f σ k p0)) :=
      ((continuous_molli4Deriv hf σ k).continuousAt (x := p0)).tendsto.comp hc_tend
    refine (hd_tend.mul hd_γ).congr fun h => ?_
    rw [hc_eq h]; ring
  have ht0 := hstep 0 (fun _ => p0) continuous_const rfl (fun _ => rfl)
  have ht1 := hstep 1 q0 (continuous_vec4_sf ((hγ_cont 0).comp (continuous_const.add continuous_id))
    continuous_const continuous_const continuous_const)
    (funext fun k => by fin_cases k <;> simp [q0, p0]) (fun _ => rfl)
  have ht2 := hstep 2 q1 (continuous_vec4_sf ((hγ_cont 0).comp (continuous_const.add continuous_id))
    ((hγ_cont 1).comp (continuous_const.add continuous_id)) continuous_const continuous_const)
    (funext fun k => by fin_cases k <;> simp [q1, p0]) (fun _ => rfl)
  have ht3 := hstep 3 q2 (continuous_vec4_sf ((hγ_cont 0).comp (continuous_const.add continuous_id))
    ((hγ_cont 1).comp (continuous_const.add continuous_id))
    ((hγ_cont 2).comp (continuous_const.add continuous_id)) continuous_const)
    (funext fun k => by fin_cases k <;> simp [q2, p0]) (fun _ => rfl)
  have hsum := ((ht0.add ht1).add ht2).add ht3
  rw [Fin.sum_univ_four]
  refine hsum.congr fun h => ?_
  have hu0 : Function.update p0 0 (γ (t₀ + h) 0) = q0 h := funext fun j => by fin_cases j <;> simp [q0]
  have hu1 : Function.update (q0 h) 1 (γ (t₀ + h) 1) = q1 h := funext fun j => by fin_cases j <;> simp [q0, q1]
  have hu2 : Function.update (q1 h) 2 (γ (t₀ + h) 2) = q2 h := funext fun j => by fin_cases j <;> simp [q1, q2]
  have hu3 : Function.update (q2 h) 3 (γ (t₀ + h) 3) = γ (t₀ + h) := funext fun j => by fin_cases j <;> simp [q2]
  rw [hu0, hu1, hu2, hu3, smul_eq_mul]; ring

private lemma molli4Deriv_norm_sq_le_one {f : SU2 → ℝ} (hf : IsChordalLip1 f) {σ : ℝ} (hσ : 0 < σ)
    (p : Fin 4 → ℝ) :
    qnormSq (fun k => molli4Deriv f σ k p) ≤ 1 := by
  set g : Fin 4 → ℝ := fun k => molli4Deriv f σ k p
  have hd : HasDerivAt (fun s : ℝ => molli4 f σ (fun k => p k + s * g k)) (qnormSq g) 0 := by
    have h1 := hasDerivAt_molli4_comp hf hσ (γ := fun s k => p k + s * g k) (v := g) (t₀ := 0)
      (fun k => continuous_const.add (continuous_id.mul continuous_const))
      (fun k => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g k)).const_add (p k))
    have heq : (∑ k : Fin 4, molli4Deriv f σ k (fun k => p k + 0 * g k) * g k) = qnormSq g := by
      have hp0 : (fun k : Fin 4 => p k + 0 * g k) = p := funext fun k => by simp
      rw [hp0, Fin.sum_univ_four]; unfold qnormSq qdot g; ring
    rwa [heq] at h1
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hle : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ • (molli4 f σ (fun k => p k + (0 + h) * g k) - molli4 f σ (fun k => p k + 0 * g k)) ≤
      Real.sqrt (qnormSq g) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [zero_add, smul_eq_mul]
    have hlip := molli4_lip1 hf σ (fun k => p k + h * g k) p
    have hdiff : (fun k => p k + h * g k) - p = fun k => h * g k := funext fun k => by simp
    have hnsq : qnormSq (fun k => h * g k) = h ^ 2 * qnormSq g := by unfold qnormSq qdot; ring
    rw [hdiff, hnsq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le] at hlip
    have h0 : (fun k => p k + 0 * g k) = p := funext fun k => by simp
    rw [h0]
    have h1 := (le_abs_self _).trans hlip
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
    rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at h2
    exact h2
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx => ne_of_gt hx
  have hlim : qnormSq g ≤ Real.sqrt (qnormSq g) :=
    le_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 hsub)) hle
  have hnn : 0 ≤ qnormSq g := qnormSq_nonneg g
  have hsq : qnormSq g ^ 2 ≤ qnormSq g := by
    have h1 := pow_le_pow_left₀ hnn hlim 2
    rwa [Real.sq_sqrt hnn] at h1
  nlinarith

/-- Helper: `B⁴` parametrization `pB x t α β = (x, t √(1-x²) cos α, t √(1-x²) sin α cos β, t √(1-x²) sin α sin β)`. -/
private def pB4 (x t α β : ℝ) : Fin 4 → ℝ :=
  ![x, t * Real.sqrt (1 - x ^ 2) * Real.cos α,
       t * Real.sqrt (1 - x ^ 2) * Real.sin α * Real.cos β,
       t * Real.sqrt (1 - x ^ 2) * Real.sin α * Real.sin β]

private lemma continuous_pB4 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) :=
  continuous_vec4_sf
    (continuous_fst.comp (continuous_fst.comp continuous_fst))
    (((continuous_snd.comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_const.sub ((continuous_fst.comp (continuous_fst.comp continuous_fst)).pow 2)).sqrt)).mul
      (Real.continuous_cos.comp (continuous_snd.comp continuous_fst)))
    ((((continuous_snd.comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_const.sub ((continuous_fst.comp (continuous_fst.comp continuous_fst)).pow 2)).sqrt)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul (Real.continuous_cos.comp continuous_snd))
    ((((continuous_snd.comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_const.sub ((continuous_fst.comp (continuous_fst.comp continuous_fst)).pow 2)).sqrt)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul (Real.continuous_sin.comp continuous_snd))

/-- Helper: `∫_0^π sin α cos α = 0`. -/
private lemma integral_sin_mul_cos_pi : ∫ α in (0 : ℝ)..Real.pi, Real.sin α * Real.cos α = 0 := by
  have hF : ∀ α ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.sin s ^ 2) (Real.sin α * Real.cos α) α := fun α _ => by
    convert ((Real.hasDerivAt_sin α).mul (Real.hasDerivAt_sin α)).const_mul (1 / 2 : ℝ) using 1
    · funext s; simp only [Pi.mul_apply]; ring
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous _).intervalIntegrable _ _)]; simp

/-- Helper: pointwise `B⁴` divergence identity in spherical-slice coordinates `(x, t, α, β)`. -/
private lemma b4_div_pointwise_identity {κ x : ℝ} (hp : 0 < 1 - x ^ 2) (φ t α β hval d0 d1 d2 d3 : ℝ) :
    let m := su2MeanCos κ
    let r := Real.sqrt (1 - x ^ 2)
    let dhdx := d0 + d1 * (-(t * x / r) * Real.cos α) +
      d2 * (-(t * x / r) * Real.sin α * Real.cos β) +
      d3 * (-(t * x / r) * Real.sin α * Real.sin β)
    let dhdt := d1 * (r * Real.cos α) +
      d2 * (r * Real.sin α * Real.cos β) +
      d3 * (r * Real.sin α * Real.sin β)
    let dhdα := d1 * (-(t * r * Real.sin α)) +
      d2 * (t * r * Real.cos α * Real.cos β) +
      d3 * (t * r * Real.cos α * Real.sin β)
    Real.cos φ * (t ^ 2 * (-(3 * r * (x - m) * Real.exp (κ * x))) * hval * Real.sin α +
        t ^ 2 * su2StreamA κ x * dhdx * Real.sin α) +
      (Real.cos φ * (3 * t ^ 2 * r * (x - m) * Real.exp (κ * x) * hval * Real.sin α +
        t ^ 3 * r * (x - m) * Real.exp (κ * x) * dhdt * Real.sin α) +
      Real.sin φ * (Real.exp (κ * x) * (1 - x ^ 2) * (2 * t * Real.sin α * Real.cos α * hval +
        t ^ 2 * Real.sin α * Real.cos α * dhdt))) +
      Real.sin φ * (-(Real.exp (κ * x) * (1 - x ^ 2) * (2 * t * Real.sin α * Real.cos α * hval +
        t * Real.sin α ^ 2 * dhdα))) =
    t ^ 2 * (1 - x ^ 2) * r * Real.sin α *
      (d0 * (su2BeckmannA κ x * Real.cos φ) +
       d1 * (su2BeckmannB κ x * (t * r * Real.cos α) * Real.cos φ + Real.exp (κ * x) * Real.sin φ) +
       d2 * (su2BeckmannB κ x * (t * r * Real.sin α * Real.cos β) * Real.cos φ) +
       d3 * (su2BeckmannB κ x * (t * r * Real.sin α * Real.sin β) * Real.cos φ)) := by
  intro m r dhdx dhdt dhdα
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hp.le
  have hr3 : r ^ 3 = (1 - x ^ 2) * r := by rw [pow_succ, hr2]
  have hsc : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  have hsc3 : Real.sin α ^ 3 = Real.sin α * (1 - Real.cos α ^ 2) := by
    rw [pow_succ, hsc]; ring
  have hA_eq : su2BeckmannA κ x = su2StreamA κ x / ((1 - x ^ 2) * r) := by
    unfold su2BeckmannA su2TildeA
    rw [mul_div_assoc', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  unfold su2BeckmannB
  rw [hA_eq]
  dsimp only [dhdx, dhdt, dhdα, m]
  set A := su2StreamA κ x
  set E := Real.exp (κ * x)
  set cφ := Real.cos φ
  set sφ := Real.sin φ
  set cα := Real.cos α
  set sα := Real.sin α
  set cβ := Real.cos β
  set sβ := Real.sin β
  field_simp [hp.ne', hr.ne']
  ring_nf
  simp only [hr2, hr3, hsc, hsc3]
  ring

/-- Helper: `B⁴` majorant integral over `[-1 + ε, 1 - ε] × [0, 1] × [0, π] × [0, 2π]` is `≤ 4 π Z₁ c_⊥`. -/
private lemma b4_maj_integral_le {κ : ℝ} (hκ : 0 < κ) (φ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    let m := su2MeanCos κ
    let maj : ℝ → ℝ → ℝ → ℝ := fun x t α =>
      t ^ 2 * Real.sin α * (1 / 2 : ℝ) * (((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
        (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * su2Q x m (su2TildeA κ x) * Real.cos φ ^ 2 +
          2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * su2BeckmannB κ x * (t * Real.sqrt (1 - x ^ 2) * Real.cos α) *
            Real.cos φ * Real.sin φ +
          (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin φ ^ 2))
    (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ _β in (0 : ℝ)..(2 * Real.pi), maj x t α) ≤
      4 * Real.pi * su2Z1 κ * su2CPerp κ := by
  intro m maj
  have hle_eps : -1 + ε ≤ 1 - ε := by linarith [hε.2]
  have hA_cont : Continuous (su2StreamA κ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_su2StreamA κ s).continuousAt
  let g_maj : ℝ → ℝ := fun x =>
    (2 * Real.pi / 3) * ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) +
      (su2Q x m (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.cos φ ^ 2 +
        (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin φ ^ 2))
  have hinner : ∀ x ∈ Icc (-1 + ε) (1 - ε),
      (∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ _β in (0 : ℝ)..(2 * Real.pi), maj x t α) = g_maj x := by
    intro x _
    set C0 : ℝ := (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) +
      (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * su2Q x m (su2TildeA κ x) * Real.cos φ ^ 2 +
        (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin φ ^ 2)
    set C1 : ℝ := 2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * su2BeckmannB κ x * Real.sqrt (1 - x ^ 2) * Real.cos φ * Real.sin φ
    have hα_int : ∀ t : ℝ, (∫ α in (0 : ℝ)..Real.pi, ∫ _β in (0 : ℝ)..(2 * Real.pi), maj x t α) = 2 * Real.pi * C0 * t ^ 2 := fun t => by
      simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hpt : (fun α => 2 * Real.pi * maj x t α) =
          fun α => (Real.pi * t ^ 2 * C0) * Real.sin α + (Real.pi * t ^ 3 * C1) * (Real.sin α * Real.cos α) := by
        funext α; dsimp only [maj, C0, C1]; ring
      have hia : IntervalIntegrable (fun α => Real.pi * t ^ 2 * C0 * Real.sin α) volume 0 Real.pi :=
        (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
      have hib : IntervalIntegrable (fun α => Real.pi * t ^ 3 * C1 * (Real.sin α * Real.cos α)) volume 0 Real.pi :=
        (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
      rw [hpt, intervalIntegral.integral_add hia hib,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
        Real.cos_pi, Real.cos_zero, integral_sin_mul_cos_pi]
      ring
    simp_rw [hα_int, intervalIntegral.integral_const_mul, integral_pow]; dsimp only [C0, g_maj]; norm_num; ring
  have hcongr_m : (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ _β in (0 : ℝ)..(2 * Real.pi), maj x t α) =
      ∫ x in (-1 + ε)..(1 - ε), g_maj x :=
    intervalIntegral.integral_congr fun x hx => hinner x (uIcc_of_le hle_eps ▸ hx)
  have hQ_int : IntervalIntegrable (fun x => su2Q x m (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) volume (-1) 1 := by
    have haes : AEStronglyMeasurable (fun x => su2Q x m (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
        (volume.restrict (uIoc (-1 : ℝ) 1)) := by
      have hta_c : ContinuousOn (su2TildeA κ) (Ioo (-1 : ℝ) 1) := by
        unfold su2TildeA
        exact ((continuous_const.mul continuous_id).neg.rexp.mul hA_cont).continuousOn.div
          ((continuous_const.sub (continuous_id.pow 2)).mul ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousOn
          fun x hx => (mul_pos (by nlinarith [hx.1, hx.2]) (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))).ne'
      have hc_ioo : ContinuousOn (fun x => su2Q x m (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) (Ioo (-1 : ℝ) 1) := by
        unfold su2Q
        exact (((((hta_c.pow 2).sub (((continuousOn_const.mul continuousOn_id).mul (continuousOn_id.sub continuousOn_const)).mul hta_c)).add
          ((continuousOn_id.sub continuousOn_const).pow 2)).mul ((continuous_const.sub (continuous_id.pow 2)).sqrt).continuousOn).mul
          ((continuous_const.mul continuous_id).rexp).continuousOn)
      have heq_m : volume.restrict (uIoc (-1 : ℝ) 1) = volume.restrict (Ioo (-1 : ℝ) 1) := by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [heq_m]; exact hc_ioo.aestronglyMeasurable measurableSet_Ioo
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := 16 * Real.exp κ) (hs := measure_Ioc_lt_top.ne)) haes ?_
    have hae_ioo : ∀ᵐ x ∂volume.restrict (uIoc (-1 : ℝ) 1), x ∈ Ioo (-1 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_ioo] with x hx
    have hta := su2TildeA_enclosure hκ hx.1 hx.2
    obtain ⟨hm0, hm1⟩ := su2MeanCos_pos_and_lt_one hκ
    have hu_le : |su2TildeA κ x| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, hm0, hm1]
    have hq_nn : 0 ≤ su2Q x m (su2TildeA κ x) := su2Q_nonneg (by nlinarith [hx.1, hx.2])
    have hq_le : su2Q x m (su2TildeA κ x) ≤ 16 := by
      unfold su2Q
      have hxm : |x - m| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hm0, hm1]
      have h1 : (su2TildeA κ x) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hu_le]
      have h2 : (x - m) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hxm]
      have h3 : |2 * x * (x - m) * su2TildeA κ x| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hax : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
        calc 2 * |x| * |x - m| * |su2TildeA κ x|
            ≤ 2 * 1 * 2 * 2 :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hax (by norm_num)) hxm (abs_nonneg _) (by norm_num))
                hu_le (abs_nonneg _) (by norm_num)
          _ = 8 := by norm_num
      linarith [(abs_le.mp h3).1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hr_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
    have he_le : Real.exp (κ * x) ≤ Real.exp κ := Real.exp_le_exp.mpr (by nlinarith [hx.2])
    calc su2Q x m (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
        ≤ 16 * 1 * Real.exp κ :=
          mul_le_mul (mul_le_mul hq_le hr_le (Real.sqrt_nonneg _) (by norm_num)) he_le (Real.exp_pos _).le (by norm_num)
      _ = 16 * Real.exp κ := by ring
  have hC_int : IntervalIntegrable (fun x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hg_int : IntervalIntegrable g_maj volume (-1) 1 :=
    (hC_int.add ((hQ_int.mul_const (Real.cos φ ^ 2)).add (hC_int.mul_const (Real.sin φ ^ 2)))).const_mul (2 * Real.pi / 3)
  have hg_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ g_maj x := fun x hx => by
    dsimp only [g_maj]; have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hq : 0 ≤ su2Q x m (su2TildeA κ x) := su2Q_nonneg (by nlinarith [hx.1, hx.2]); positivity
  have hsub_le : (∫ x in (-1 + ε)..(1 - ε), g_maj x) ≤ ∫ x in (-1 : ℝ)..1, g_maj x := by
    have hmem1 : -1 + ε ∈ uIcc (-1 : ℝ) 1 := mem_uIcc.mpr (Or.inl ⟨by linarith [hε.1], by linarith [hε.2]⟩)
    have hmem2 : 1 - ε ∈ uIcc (-1 : ℝ) 1 := mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2], by linarith [hε.1]⟩)
    have h1 := hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem1)
    have h2 := hg_int.mono_set (uIcc_subset_uIcc hmem1 hmem2)
    have h3 := hg_int.mono_set (uIcc_subset_uIcc hmem2 right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    have hnn1 : 0 ≤ ∫ x in (-1 : ℝ)..(-1 + ε), g_maj x :=
      intervalIntegral.integral_nonneg (by linarith [hε.1]) fun x hx => hg_nn x ⟨hx.1, by linarith [hx.2, hε.2]⟩
    have hnn3 : 0 ≤ ∫ x in (1 - ε)..1, g_maj x :=
      intervalIntegral.integral_nonneg (by linarith [hε.1]) fun x hx => hg_nn x ⟨by linarith [hx.1, hε.2], hx.2⟩
    linarith
  have hg_eval : (∫ x in (-1 : ℝ)..1, g_maj x) ≤ 4 * Real.pi * su2Z1 κ * su2CPerp κ := by
    dsimp only [g_maj]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hC_int ((hQ_int.mul_const _).add (hC_int.mul_const _)),
      intervalIntegral.integral_add (hQ_int.mul_const _) (hC_int.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    have hZ1_pos := su2Z1_pos κ
    have hcp_int : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) = 3 * su2Z1 κ * su2CPerp κ := by
      unfold su2CPerp; exact (mul_div_cancel₀ _ (by positivity : (3 * su2Z1 κ : ℝ) ≠ 0)).symm
    have hif_int : (∫ x in (-1 : ℝ)..1, su2Q x m (su2TildeA κ x) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) = 3 * su2Z1 κ * su2IFull κ := by
      unfold su2IFull; dsimp only [m]; exact (mul_div_cancel₀ _ (by positivity : (3 * su2Z1 κ : ℝ) ≠ 0)).symm
    rw [hcp_int, hif_int]
    have hif_lt := (su2IFull_lt_su2CPerp hκ).2
    have hcomb : Real.cos φ ^ 2 * su2IFull κ + Real.sin φ ^ 2 * su2CPerp κ ≤ su2CPerp κ := by
      calc Real.cos φ ^ 2 * su2IFull κ + Real.sin φ ^ 2 * su2CPerp κ
          ≤ Real.cos φ ^ 2 * su2CPerp κ + Real.sin φ ^ 2 * su2CPerp κ :=
            add_le_add (mul_le_mul_of_nonneg_left hif_lt.le (sq_nonneg (Real.cos φ))) le_rfl
        _ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * su2CPerp κ := by ring
        _ = su2CPerp κ := by rw [Real.sin_sq_add_cos_sq, one_mul]
    have hfac_pos : 0 < 2 * Real.pi * su2Z1 κ := by positivity
    nlinarith
  linarith [hcongr_m, hsub_le, hg_eval]

/-- Helper: bulk `B⁴` divergence integral bound `|∫ divInt| ≤ 4 π Z₁ c_⊥` for any continuous `dH` with `‖dH‖ ≤ 1`. -/
private lemma b4_rect_div_bulk_le {κ : ℝ} (hκ : 0 < κ) (φ : ℝ)
    (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hdH_cont : ∀ k, Continuous (dH k))
    (hdH_norm : ∀ p, qnormSq (fun k => dH k p) ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    let divInt : ℝ → ℝ → ℝ → ℝ → ℝ := fun x t α β =>
      t ^ 2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.sin α *
        (∑ k : Fin 4, dH k (pB4 x t α β) *
          su2BeckmannField κ φ (pB4 x t α β 0) (pB4 x t α β 1) (pB4 x t α β 2) (pB4 x t α β 3) k)
    |∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), divInt x t α β| ≤
      4 * Real.pi * su2Z1 κ * su2CPerp κ := by
  intro divInt
  set m : ℝ := su2MeanCos κ
  have hle_eps : -1 + ε ≤ 1 - ε := by linarith [hε.2]
  have h1mx_pos : ∀ x ∈ Icc (-1 + ε) (1 - ε), 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2, hε.1]
  have hA_cont : Continuous (su2StreamA κ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_su2StreamA κ s).continuousAt
  have hmd_cont : ∀ k : Fin 4, Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => dH k (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) :=
    fun k => (hdH_cont k).comp continuous_pB4
  let maj : ℝ → ℝ → ℝ → ℝ := fun x t α =>
    t ^ 2 * Real.sin α * (1 / 2 : ℝ) * (((1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * su2Q x m (su2TildeA κ x) * Real.cos φ ^ 2 +
        2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * su2BeckmannB κ x * (t * Real.sqrt (1 - x ^ 2) * Real.cos α) *
          Real.cos φ * Real.sin φ +
        (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin φ ^ 2))
  have hpt_div : ∀ x ∈ Icc (-1 + ε) (1 - ε), ∀ t ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) Real.pi, ∀ β : ℝ,
      |divInt x t α β| ≤ maj x t α := by
    intro x hx t ht α hα β
    have hp : 0 < 1 - x ^ 2 := h1mx_pos x hx
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc hα
    have hx1 : -1 < x := by linarith [hx.1, hε.1]
    have hx2 : x < 1 := by linarith [hx.2, hε.1]
    set p := pB4 x t α β
    set J : Fin 4 → ℝ := su2BeckmannField κ φ (p 0) (p 1) (p 2) (p 3)
    set g : Fin 4 → ℝ := fun k => dH k p
    have hdot_le : |∑ k : Fin 4, g k * J k| ≤ Real.sqrt (qnormSq J) := by
      have hcs := qdot_sq_le g J
      have hg1 : qnormSq g ≤ 1 := hdH_norm p
      have hJnn : 0 ≤ qnormSq J := qnormSq_nonneg J
      have hq : ∑ k : Fin 4, g k * J k = qdot g J := by rw [Fin.sum_univ_four]; rfl
      rw [hq]; exact (Real.le_sqrt (abs_nonneg _) hJnn).mpr (by rw [sq_abs]; exact hcs.trans (by nlinarith))
    have hamgm : Real.sqrt (qnormSq J) ≤ (1 / 2 : ℝ) * (Real.exp (κ * x) + Real.exp (-(κ * x)) * qnormSq J) := by
      have he : 0 < Real.exp (κ * x) := Real.exp_pos _
      have hsq : 0 ≤ (Real.sqrt (Real.exp (κ * x)) - Real.sqrt (Real.exp (-(κ * x)) * qnormSq J)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (Real.exp (κ * x)) ^ 2 = Real.exp (κ * x) := Real.sq_sqrt he.le
      have h2 : Real.sqrt (Real.exp (-(κ * x)) * qnormSq J) ^ 2 = Real.exp (-(κ * x)) * qnormSq J :=
        Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (qnormSq_nonneg J))
      have hprod : Real.sqrt (Real.exp (κ * x)) * Real.sqrt (Real.exp (-(κ * x)) * qnormSq J) = Real.sqrt (qnormSq J) := by
        rw [← Real.sqrt_mul he.le]; congr 1; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      nlinarith
    have hb4 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 1 := by
      simp only [p, pB4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsc1 := Real.sin_sq_add_cos_sq α; have hsc2 := Real.sin_sq_add_cos_sq β
      have hr2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hp.le
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hexp : x ^ 2 + (t * Real.sqrt (1 - x ^ 2) * Real.cos α) ^ 2 +
          (t * Real.sqrt (1 - x ^ 2) * Real.sin α * Real.cos β) ^ 2 +
          (t * Real.sqrt (1 - x ^ 2) * Real.sin α * Real.sin β) ^ 2 =
          x ^ 2 + t ^ 2 * Real.sqrt (1 - x ^ 2) ^ 2 *
            (Real.cos α ^ 2 + Real.sin α ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2)) := by ring
      have htr : Real.cos α ^ 2 + Real.sin α ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) = 1 := by
        linear_combination hsc1 + Real.sin α ^ 2 * hsc2
      rw [hexp, hr2, htr, mul_one]; nlinarith
    have hJ_le := su2BeckmannField_norm_sq_le (κ := κ) (φ := φ) hx1 hx2 hb4
    have hJ_eq : qnormSq J = (J 0) ^ 2 + (J 1) ^ 2 + (J 2) ^ 2 + (J 3) ^ 2 := by unfold qnormSq qdot; ring
    have hJ_bd : Real.exp (-(κ * x)) * qnormSq J ≤
        Real.exp (κ * x) / (1 - x ^ 2) * su2Q x m (su2TildeA κ x) * Real.cos φ ^ 2 +
        2 * su2BeckmannB κ x * (t * Real.sqrt (1 - x ^ 2) * Real.cos α) * Real.cos φ * Real.sin φ +
        Real.exp (κ * x) * Real.sin φ ^ 2 := by
      rw [hJ_eq]
      have hmul := mul_le_mul_of_nonneg_left hJ_le (Real.exp_pos (-(κ * x))).le
      have he1 : Real.exp (-(κ * x)) * Real.exp (2 * κ * x) = Real.exp (κ * x) := by rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(κ * x)) * Real.exp (κ * x) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hp1 : p 1 = t * Real.sqrt (1 - x ^ 2) * Real.cos α := rfl
      rw [hp1] at hmul
      refine hmul.trans (le_of_eq ?_)
      calc Real.exp (-(κ * x)) * (Real.exp (2 * κ * x) / (1 - x ^ 2) * su2Q x m (su2TildeA κ x) * Real.cos φ ^ 2 +
            2 * su2BeckmannB κ x * (t * Real.sqrt (1 - x ^ 2) * Real.cos α) * Real.exp (κ * x) * Real.cos φ * Real.sin φ +
            Real.exp (2 * κ * x) * Real.sin φ ^ 2)
          = (Real.exp (-(κ * x)) * Real.exp (2 * κ * x)) / (1 - x ^ 2) * su2Q x m (su2TildeA κ x) * Real.cos φ ^ 2 +
            2 * su2BeckmannB κ x * (t * Real.sqrt (1 - x ^ 2) * Real.cos α) *
              (Real.exp (-(κ * x)) * Real.exp (κ * x)) * Real.cos φ * Real.sin φ +
            (Real.exp (-(κ * x)) * Real.exp (2 * κ * x)) * Real.sin φ ^ 2 := by ring
        _ = _ := by rw [he1, he2]; ring
    have hfac_nn : 0 ≤ t ^ 2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.sin α := by positivity
    dsimp only [divInt, maj]; rw [abs_mul, abs_of_nonneg hfac_nn]
    have h1 : |∑ k : Fin 4, g k * J k| ≤
        (1 / 2 : ℝ) * (Real.exp (κ * x) +
          (Real.exp (κ * x) / (1 - x ^ 2) * su2Q x m (su2TildeA κ x) * Real.cos φ ^ 2 +
           2 * su2BeckmannB κ x * (t * Real.sqrt (1 - x ^ 2) * Real.cos α) * Real.cos φ * Real.sin φ +
           Real.exp (κ * x) * Real.sin φ ^ 2)) := by linarith [hdot_le, hamgm, hJ_bd]
    refine (mul_le_mul_of_nonneg_left h1 hfac_nn).trans (le_of_eq ?_)
    field_simp [hp.ne']
  have hdiv_cont : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => divInt q.1.1.1 q.1.1.2 q.1.2 q.2)
      (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) := by
    have hx : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1) := continuous_fst.comp (continuous_fst.comp continuous_fst)
    have ht : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2) := continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hα : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
    have hβ : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.2) := continuous_snd
    have hta_c : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => su2TildeA κ q.1.1.1)
        (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) := by
      unfold su2TildeA
      refine (((continuous_const.mul hx).neg.rexp.mul (hA_cont.comp hx)).continuousOn).div
        (((continuous_const.sub (hx.pow 2)).mul ((continuous_const.sub (hx.pow 2)).sqrt)).continuousOn)
        (by rintro q ⟨⟨⟨hqx, _⟩, _⟩, _⟩; exact (mul_pos (h1mx_pos q.1.1.1 hqx) (Real.sqrt_pos.mpr (h1mx_pos q.1.1.1 hqx))).ne')
    have hBA_c : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => su2BeckmannA κ q.1.1.1)
        (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) :=
      ((continuous_const.mul hx).rexp).continuousOn.mul hta_c
    have hBB_c : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => su2BeckmannB κ q.1.1.1)
        (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) := by
      unfold su2BeckmannB
      refine ((((hx.sub continuous_const).mul ((continuous_const.mul hx).rexp)).continuousOn).sub
        (hx.continuousOn.mul hBA_c)).div (continuous_const.sub (hx.pow 2)).continuousOn
        (by rintro q ⟨⟨⟨hqx, _⟩, _⟩, _⟩; exact (h1mx_pos q.1.1.1 hqx).ne')
    have hr : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Real.sqrt (1 - q.1.1.1 ^ 2)) := (continuous_const.sub (hx.pow 2)).sqrt
    have hsum_c : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        ∑ k : Fin 4, dH k (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) *
          su2BeckmannField κ φ (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2 0) (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2 1)
            (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2 2) (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2 3) k)
        (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) := by
      simp_rw [Fin.sum_univ_four]
      unfold su2BeckmannField pB4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ((((hmd_cont 0).continuousOn.mul (hBA_c.mul continuousOn_const)).add
        ((hmd_cont 1).continuousOn.mul (((hBB_c.mul ((ht.mul hr).mul (Real.continuous_cos.comp hα)).continuousOn).mul continuousOn_const).add
          (((continuous_const.mul hx).rexp).mul continuous_const).continuousOn))).add
        ((hmd_cont 2).continuousOn.mul ((hBB_c.mul (((ht.mul hr).mul (Real.continuous_sin.comp hα)).mul (Real.continuous_cos.comp hβ)).continuousOn).mul continuousOn_const))).add
        ((hmd_cont 3).continuousOn.mul ((hBB_c.mul (((ht.mul hr).mul (Real.continuous_sin.comp hα)).mul (Real.continuous_sin.comp hβ)).continuousOn).mul continuousOn_const))
    exact ((((ht.pow 2).mul (continuous_const.sub (hx.pow 2))).mul hr).mul (Real.continuous_sin.comp hα)).continuousOn.mul hsum_c
  have hmaj_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => maj q.1.1 q.1.2 q.2)
      ((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) := by
    have hx : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.1) := continuous_fst.comp continuous_fst
    have ht : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
    have hα : Continuous (fun q : (ℝ × ℝ) × ℝ => q.2) := continuous_snd
    have hta_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => su2TildeA κ q.1.1)
        ((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) := by
      unfold su2TildeA
      refine (((continuous_const.mul hx).neg.rexp.mul (hA_cont.comp hx)).continuousOn).div
        (((continuous_const.sub (hx.pow 2)).mul ((continuous_const.sub (hx.pow 2)).sqrt)).continuousOn)
        (by rintro q ⟨⟨hqx, _⟩, _⟩; exact (mul_pos (h1mx_pos q.1.1 hqx) (Real.sqrt_pos.mpr (h1mx_pos q.1.1 hqx))).ne')
    have hB_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => su2BeckmannB κ q.1.1)
        ((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) := by
      unfold su2BeckmannB su2BeckmannA
      refine ((((hx.sub continuous_const).mul ((continuous_const.mul hx).rexp)).continuousOn).sub
        (hx.continuousOn.mul (((continuous_const.mul hx).rexp).continuousOn.mul hta_c))).div
        (continuous_const.sub (hx.pow 2)).continuousOn (by rintro q ⟨⟨hqx, _⟩, _⟩; exact (h1mx_pos q.1.1 hqx).ne')
    unfold maj su2Q
    exact ((((ht.pow 2).mul (Real.continuous_sin.comp hα)).mul continuous_const).continuousOn).mul
      ((((continuous_const.sub (hx.pow 2)).mul ((continuous_const.sub (hx.pow 2)).sqrt)).mul
        ((continuous_const.mul hx).rexp)).continuousOn.add
        ((((((continuous_const.sub (hx.pow 2)).sqrt.mul ((continuous_const.mul hx).rexp)).continuousOn.mul
          (((hta_c.pow 2).sub (((continuousOn_const.mul hx.continuousOn).mul (hx.sub continuous_const).continuousOn).mul hta_c)).add
            ((hx.sub continuous_const).pow 2).continuousOn)).mul continuousOn_const).add
          ((((((continuous_const.mul (continuous_const.sub (hx.pow 2))).mul ((continuous_const.sub (hx.pow 2)).sqrt)).continuousOn.mul
            hB_c).mul ((ht.mul ((continuous_const.sub (hx.pow 2)).sqrt)).mul (Real.continuous_cos.comp hα)).continuousOn).mul
            continuousOn_const).mul continuousOn_const)).add
          ((((continuous_const.sub (hx.pow 2)).mul ((continuous_const.sub (hx.pow 2)).sqrt)).mul
            ((continuous_const.mul hx).rexp)).mul continuous_const).continuousOn))
  have h1 := contOn_int_param (s := (Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) 0 (2 * Real.pi)
    (fun (p : (ℝ × ℝ) × ℝ) (β : ℝ) => divInt p.1.1 p.1.2 p.2 β)
    (hdiv_cont.mono (by rintro q ⟨⟨⟨hqx, _⟩, _⟩, _⟩; exact ⟨⟨⟨hqx, trivial⟩, trivial⟩, trivial⟩))
  have h2 := contOn_int_param (s := Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) 0 Real.pi
    (fun (p : ℝ × ℝ) (α : ℝ) => ∫ β in (0 : ℝ)..(2 * Real.pi), divInt p.1 p.2 α β)
    (h1.mono (by rintro q ⟨⟨hqx, _⟩, _⟩; exact ⟨⟨hqx, trivial⟩, trivial⟩))
  have h3 := contOn_int_param (s := Icc (-1 + ε) (1 - ε)) 0 1
    (fun (x t : ℝ) => ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), divInt x t α β)
    (h2.mono (by rintro q ⟨hqx, _⟩; exact ⟨hqx, trivial⟩))
  have hm1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∫ _β in (0 : ℝ)..(2 * Real.pi), maj p.1.1 p.1.2 p.2)
      ((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) :=
    ((continuousOn_const (c := 2 * Real.pi)).mul hmaj_cont).congr fun p _ => by
      simp only [Pi.mul_apply]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hm2 := contOn_int_param (s := Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) 0 Real.pi
    (fun (p : ℝ × ℝ) (α : ℝ) => ∫ _β in (0 : ℝ)..(2 * Real.pi), maj p.1 p.2 α)
    (hm1.mono (by rintro q ⟨⟨hqx, _⟩, _⟩; exact ⟨⟨hqx, trivial⟩, trivial⟩))
  have hm3 := contOn_int_param (s := Icc (-1 + ε) (1 - ε)) 0 1
    (fun (x t : ℝ) => ∫ α in (0 : ℝ)..Real.pi, ∫ _β in (0 : ℝ)..(2 * Real.pi), maj x t α)
    (hm2.mono (by rintro q ⟨hqx, _⟩; exact ⟨hqx, trivial⟩))
  have hle_maj : |∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), divInt x t α β| ≤
      ∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ _β in (0 : ℝ)..(2 * Real.pi), maj x t α := by
    calc _ ≤ ∫ x in (-1 + ε)..(1 - ε), |∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), divInt x t α β| :=
          intervalIntegral.abs_integral_le_integral_abs hle_eps
      _ ≤ _ := intervalIntegral.integral_mono_on hle_eps (h3.abs.intervalIntegrable_of_Icc hle_eps) (hm3.intervalIntegrable_of_Icc hle_eps)
          fun x hx => by
            calc _ ≤ ∫ t in (0 : ℝ)..1, |∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), divInt x t α β| :=
                  intervalIntegral.abs_integral_le_integral_abs zero_le_one
              _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
                  ((h2.comp_continuous ((continuous_const (y := x)).prodMk continuous_id) fun _ => ⟨hx, trivial⟩).abs.intervalIntegrable _ _)
                  ((hm2.comp_continuous ((continuous_const (y := x)).prodMk continuous_id) fun _ => ⟨hx, trivial⟩).intervalIntegrable _ _)
                  fun t ht => by
                    calc _ ≤ ∫ α in (0 : ℝ)..Real.pi, |∫ β in (0 : ℝ)..(2 * Real.pi), divInt x t α β| :=
                          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
                      _ ≤ _ := intervalIntegral.integral_mono_on Real.pi_pos.le
                          ((h1.comp_continuous (((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk continuous_id) fun _ => ⟨⟨hx, trivial⟩, trivial⟩).abs.intervalIntegrable _ _)
                          ((hm1.comp_continuous (((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk continuous_id) fun _ => ⟨⟨hx, trivial⟩, trivial⟩).intervalIntegrable _ _)
                          fun α hα => by
                            calc _ ≤ ∫ β in (0 : ℝ)..(2 * Real.pi), |divInt x t α β| :=
                                  intervalIntegral.abs_integral_le_integral_abs (by positivity)
                              _ ≤ _ := intervalIntegral.integral_mono_on (by positivity)
                                  ((hdiv_cont.comp_continuous ((((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk (continuous_const (y := α))).prodMk continuous_id)
                                    fun _ => ⟨⟨⟨hx, trivial⟩, trivial⟩, trivial⟩).abs.intervalIntegrable _ _)
                                  intervalIntegrable_const fun β _ => hpt_div x hx t ht α hα β
  exact hle_maj.trans (b4_maj_integral_le hκ φ hε)

private def b4Ux (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (x t α β : ℝ) : ℝ :=
  Real.cos φ * (t ^ 2 * su2StreamA κ x * H (pB4 x t α β) * Real.sin α)

private def b4dUdx (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ) (x t α β : ℝ) : ℝ :=
  let dhdx := dH 0 (pB4 x t α β) +
    dH 1 (pB4 x t α β) * (-(t * x / Real.sqrt (1 - x ^ 2)) * Real.cos α) +
    dH 2 (pB4 x t α β) * (-(t * x / Real.sqrt (1 - x ^ 2)) * Real.sin α * Real.cos β) +
    dH 3 (pB4 x t α β) * (-(t * x / Real.sqrt (1 - x ^ 2)) * Real.sin α * Real.sin β)
  Real.cos φ * (t ^ 2 * (-(3 * Real.sqrt (1 - x ^ 2) * (x - su2MeanCos κ) * Real.exp (κ * x))) *
      H (pB4 x t α β) * Real.sin α + t ^ 2 * su2StreamA κ x * dhdx * Real.sin α)

private def b4dVtdt (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ) (x t α β : ℝ) : ℝ :=
  let dhdt := dH 1 (pB4 x t α β) * (Real.sqrt (1 - x ^ 2) * Real.cos α) +
    dH 2 (pB4 x t α β) * (Real.sqrt (1 - x ^ 2) * Real.sin α * Real.cos β) +
    dH 3 (pB4 x t α β) * (Real.sqrt (1 - x ^ 2) * Real.sin α * Real.sin β)
  Real.cos φ * (3 * t ^ 2 * Real.sqrt (1 - x ^ 2) * (x - su2MeanCos κ) * Real.exp (κ * x) * H (pB4 x t α β) * Real.sin α +
      t ^ 3 * Real.sqrt (1 - x ^ 2) * (x - su2MeanCos κ) * Real.exp (κ * x) * dhdt * Real.sin α) +
    Real.sin φ * (Real.exp (κ * x) * (1 - x ^ 2) * (2 * t * Real.sin α * Real.cos α * H (pB4 x t α β) +
      t ^ 2 * Real.sin α * Real.cos α * dhdt))

private def b4dWdα (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ) (x t α β : ℝ) : ℝ :=
  let dhdα := dH 1 (pB4 x t α β) * (-(t * Real.sqrt (1 - x ^ 2) * Real.sin α)) +
    dH 2 (pB4 x t α β) * (t * Real.sqrt (1 - x ^ 2) * Real.cos α * Real.cos β) +
    dH 3 (pB4 x t α β) * (t * Real.sqrt (1 - x ^ 2) * Real.cos α * Real.sin β)
  Real.sin φ * (-(Real.exp (κ * x) * (1 - x ^ 2) * (2 * t * Real.sin α * Real.cos α * H (pB4 x t α β) +
      t * Real.sin α ^ 2 * dhdα)))

private lemma b4dUdx_continuousOn (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont : Continuous H) (hdH_cont : ∀ k, Continuous (dH k)) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => b4dUdx κ φ H dH q.1.1.1 q.1.1.2 q.1.2 q.2)
      (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) := by
  have h1mx_pos : ∀ x ∈ Icc (-1 + ε) (1 - ε), 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2, hε.1]
  have hhB_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => H (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) := hH_cont.comp continuous_pB4
  have hA_cont : Continuous (su2StreamA κ) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_su2StreamA κ s).continuousAt
  have hmd_cont : ∀ k : Fin 4, Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => dH k (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) :=
    fun k => (hdH_cont k).comp continuous_pB4
  have hx : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1) := continuous_fst.comp (continuous_fst.comp continuous_fst)
  have ht : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2) := continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hα : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
  have hinv_r : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => -(q.1.1.2 * q.1.1.1 / Real.sqrt (1 - q.1.1.1 ^ 2)))
      (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) :=
    ((ht.mul hx).continuousOn.div ((continuous_const.sub (hx.pow 2)).sqrt).continuousOn
      (by rintro q ⟨⟨⟨hqx, _⟩, _⟩, _⟩; exact (Real.sqrt_pos.mpr (h1mx_pos q.1.1.1 hqx)).ne')).neg
  have hdhdx_c : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      dH 0 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) +
      dH 1 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (-(q.1.1.2 * q.1.1.1 / Real.sqrt (1 - q.1.1.1 ^ 2)) * Real.cos q.1.2) +
      dH 2 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (-(q.1.1.2 * q.1.1.1 / Real.sqrt (1 - q.1.1.1 ^ 2)) * Real.sin q.1.2 * Real.cos q.2) +
      dH 3 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (-(q.1.1.2 * q.1.1.1 / Real.sqrt (1 - q.1.1.1 ^ 2)) * Real.sin q.1.2 * Real.sin q.2))
      (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) :=
    ((((hmd_cont 0).continuousOn.add ((hmd_cont 1).continuousOn.mul (hinv_r.mul (Real.continuous_cos.comp hα).continuousOn))).add
      ((hmd_cont 2).continuousOn.mul ((hinv_r.mul (Real.continuous_sin.comp hα).continuousOn).mul (Real.continuous_cos.comp continuous_snd).continuousOn))).add
      ((hmd_cont 3).continuousOn.mul ((hinv_r.mul (Real.continuous_sin.comp hα).continuousOn).mul (Real.continuous_sin.comp continuous_snd).continuousOn)))
  have ht1 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      q.1.1.2 ^ 2 * (-(3 * Real.sqrt (1 - q.1.1.1 ^ 2) * (q.1.1.1 - su2MeanCos κ) * Real.exp (κ * q.1.1.1))) *
        H (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * Real.sin q.1.2) :=
    ((((ht.pow 2).mul ((((continuous_const.mul ((continuous_const.sub (hx.pow 2)).sqrt)).mul (hx.sub continuous_const)).mul
      ((continuous_const.mul hx).rexp)).neg)).mul hhB_cont).mul (Real.continuous_sin.comp hα))
  have ht2 : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      q.1.1.2 ^ 2 * su2StreamA κ q.1.1.1 *
        (dH 0 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) +
          dH 1 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (-(q.1.1.2 * q.1.1.1 / Real.sqrt (1 - q.1.1.1 ^ 2)) * Real.cos q.1.2) +
          dH 2 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (-(q.1.1.2 * q.1.1.1 / Real.sqrt (1 - q.1.1.1 ^ 2)) * Real.sin q.1.2 * Real.cos q.2) +
          dH 3 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (-(q.1.1.2 * q.1.1.1 / Real.sqrt (1 - q.1.1.1 ^ 2)) * Real.sin q.1.2 * Real.sin q.2)) *
        Real.sin q.1.2)
      (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) :=
    (((ht.pow 2).mul (hA_cont.comp hx)).continuousOn.mul hdhdx_c).mul (Real.continuous_sin.comp hα).continuousOn
  unfold b4dUdx; exact continuousOn_const.mul (ht1.continuousOn.add ht2)

private lemma b4dVtdt_continuous (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont : Continuous H) (hdH_cont : ∀ k, Continuous (dH k)) :
    Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => b4dVtdt κ φ H dH q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hhB_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => H (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) := hH_cont.comp continuous_pB4
  have hmd_cont : ∀ k : Fin 4, Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => dH k (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) :=
    fun k => (hdH_cont k).comp continuous_pB4
  have hx : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1) := continuous_fst.comp (continuous_fst.comp continuous_fst)
  have ht : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2) := continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hα : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
  have hβ : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.2) := continuous_snd
  have hr : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Real.sqrt (1 - q.1.1.1 ^ 2)) := (continuous_const.sub (hx.pow 2)).sqrt
  have he : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Real.exp (κ * q.1.1.1)) := (continuous_const.mul hx).rexp
  have hdhdt_c : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      dH 1 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (Real.sqrt (1 - q.1.1.1 ^ 2) * Real.cos q.1.2) +
      dH 2 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (Real.sqrt (1 - q.1.1.1 ^ 2) * Real.sin q.1.2 * Real.cos q.2) +
      dH 3 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (Real.sqrt (1 - q.1.1.1 ^ 2) * Real.sin q.1.2 * Real.sin q.2)) :=
    (((hmd_cont 1).mul (hr.mul (Real.continuous_cos.comp hα))).add
      ((hmd_cont 2).mul ((hr.mul (Real.continuous_sin.comp hα)).mul (Real.continuous_cos.comp hβ)))).add
      ((hmd_cont 3).mul ((hr.mul (Real.continuous_sin.comp hα)).mul (Real.continuous_sin.comp hβ)))
  unfold b4dVtdt
  exact (continuous_const.mul (((((((continuous_const.mul (ht.pow 2)).mul hr).mul (hx.sub continuous_const)).mul he).mul hhB_cont).mul (Real.continuous_sin.comp hα)).add
    ((((((ht.pow 3).mul hr).mul (hx.sub continuous_const)).mul he).mul hdhdt_c).mul (Real.continuous_sin.comp hα)))).add
    (continuous_const.mul ((he.mul (continuous_const.sub (hx.pow 2))).mul
      ((((((continuous_const.mul ht).mul (Real.continuous_sin.comp hα)).mul (Real.continuous_cos.comp hα)).mul hhB_cont)).add
        ((((ht.pow 2).mul (Real.continuous_sin.comp hα)).mul (Real.continuous_cos.comp hα)).mul hdhdt_c))))

private lemma b4dWdα_continuous (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont : Continuous H) (hdH_cont : ∀ k, Continuous (dH k)) :
    Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => b4dWdα κ φ H dH q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hhB_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => H (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) := hH_cont.comp continuous_pB4
  have hmd_cont : ∀ k : Fin 4, Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => dH k (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) :=
    fun k => (hdH_cont k).comp continuous_pB4
  have hx : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1) := continuous_fst.comp (continuous_fst.comp continuous_fst)
  have ht : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2) := continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hα : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
  have hβ : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.2) := continuous_snd
  have hr : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Real.sqrt (1 - q.1.1.1 ^ 2)) := (continuous_const.sub (hx.pow 2)).sqrt
  have he : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Real.exp (κ * q.1.1.1)) := (continuous_const.mul hx).rexp
  have hdhdα_c : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      dH 1 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (-(q.1.1.2 * Real.sqrt (1 - q.1.1.1 ^ 2) * Real.sin q.1.2)) +
      dH 2 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (q.1.1.2 * Real.sqrt (1 - q.1.1.1 ^ 2) * Real.cos q.1.2 * Real.cos q.2) +
      dH 3 (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2) * (q.1.1.2 * Real.sqrt (1 - q.1.1.1 ^ 2) * Real.cos q.1.2 * Real.sin q.2)) :=
    (((hmd_cont 1).mul ((ht.mul hr).mul (Real.continuous_sin.comp hα)).neg).add
      ((hmd_cont 2).mul (((ht.mul hr).mul (Real.continuous_cos.comp hα)).mul (Real.continuous_cos.comp hβ)))).add
      ((hmd_cont 3).mul (((ht.mul hr).mul (Real.continuous_cos.comp hα)).mul (Real.continuous_sin.comp hβ)))
  unfold b4dWdα
  exact continuous_const.mul ((he.mul (continuous_const.sub (hx.pow 2))).mul
    (((((continuous_const.mul ht).mul (Real.continuous_sin.comp hα)).mul (Real.continuous_cos.comp hα)).mul hhB_cont).add
      ((ht.mul ((Real.continuous_sin.comp hα).pow 2)).mul hdhdα_c))).neg

private lemma b4_int_U_eq (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont : Continuous H) (hdH_cont : ∀ k, Continuous (dH k))
    (hH_comp : ∀ (γ : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t₀ : ℝ),
      (∀ k, Continuous (fun s => γ s k)) → (∀ k, HasDerivAt (fun s => γ s k) (v k) t₀) →
      HasDerivAt (fun s => H (γ s)) (∑ k : Fin 4, dH k (γ t₀) * v k) t₀)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      b4dUdx κ φ H dH x t α β) =
    ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β) := by
  have hle_eps : -1 + ε ≤ 1 - ε := by linarith [hε.2]
  have h1mx_pos : ∀ x ∈ Icc (-1 + ε) (1 - ε), 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2, hε.1]
  have hhB_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => H (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) := hH_cont.comp continuous_pB4
  have hA_cont : Continuous (su2StreamA κ) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_su2StreamA κ s).continuousAt
  have hdUdx_cont := b4dUdx_continuousOn κ φ H dH hH_cont hdH_cont hε
  have hUx_d : ∀ x ∈ Icc (-1 + ε) (1 - ε), ∀ t α β, HasDerivAt (fun s => b4Ux κ φ H s t α β) (b4dUdx κ φ H dH x t α β) x := by
    intro x hx t α β
    have hp : 0 < 1 - x ^ 2 := h1mx_pos x hx
    have hr_d : HasDerivAt (fun s => Real.sqrt (1 - s ^ 2)) (-(x / Real.sqrt (1 - x ^ 2))) x := by
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
        convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
        · funext s; simp only [Pi.mul_apply, id_eq]; ring
        · simp only [id_eq]; ring
      have h1 : HasDerivAt (fun s => 1 - s ^ 2) (-(2 * x)) x := by convert (hasDerivAt_const x (1 : ℝ)).sub hp2 using 1; ring
      convert h1.sqrt hp.ne' using 1
      have hr : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp [hr]
    have hpB_d := hH_comp (fun s => pB4 s t α β)
      ![1, -(t * x / Real.sqrt (1 - x ^ 2)) * Real.cos α,
          -(t * x / Real.sqrt (1 - x ^ 2)) * Real.sin α * Real.cos β,
          -(t * x / Real.sqrt (1 - x ^ 2)) * Real.sin α * Real.sin β] x
      (fun k => (continuous_apply k).comp
        (continuous_pB4.comp (((continuous_id.prodMk (continuous_const (y := t))).prodMk (continuous_const (y := α))).prodMk (continuous_const (y := β)))))
      (fun k => by
        fin_cases k
        · change HasDerivAt (fun s => s) 1 x; exact hasDerivAt_id' x
        · change HasDerivAt (fun s => t * Real.sqrt (1 - s ^ 2) * Real.cos α) (-(t * x / Real.sqrt (1 - x ^ 2)) * Real.cos α) x
          convert ((hr_d.const_mul t).mul_const (Real.cos α)) using 1; ring
        · change HasDerivAt (fun s => t * Real.sqrt (1 - s ^ 2) * Real.sin α * Real.cos β) (-(t * x / Real.sqrt (1 - x ^ 2)) * Real.sin α * Real.cos β) x
          convert (((hr_d.const_mul t).mul_const (Real.sin α)).mul_const (Real.cos β)) using 1; ring
        · change HasDerivAt (fun s => t * Real.sqrt (1 - s ^ 2) * Real.sin α * Real.sin β) (-(t * x / Real.sqrt (1 - x ^ 2)) * Real.sin α * Real.sin β) x
          convert (((hr_d.const_mul t).mul_const (Real.sin α)).mul_const (Real.sin β)) using 1; ring)
    have hmul := (((hasDerivAt_su2StreamA κ x).const_mul (t ^ 2)).mul hpB_d).mul_const (Real.sin α) |>.const_mul (Real.cos φ)
    unfold b4Ux b4dUdx; convert hmul using 1
    rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hIβ_U := contOn_int_param (s := (Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) 0 (2 * Real.pi)
    (fun (p : (ℝ × ℝ) × ℝ) (β : ℝ) => b4dUdx κ φ H dH p.1.1 p.1.2 p.2 β)
    (hdUdx_cont.mono (by rintro q ⟨⟨⟨hqx, _⟩, _⟩, _⟩; exact ⟨⟨⟨hqx, trivial⟩, trivial⟩, trivial⟩))
  have hIα_U := contOn_int_param (s := Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) 0 Real.pi
    (fun (p : ℝ × ℝ) (α : ℝ) => ∫ β in (0 : ℝ)..(2 * Real.pi), b4dUdx κ φ H dH p.1 p.2 α β)
    (hIβ_U.mono (by rintro q ⟨⟨hqx, _⟩, _⟩; exact ⟨⟨hqx, trivial⟩, trivial⟩))
  rw [swap_rect_sf hle_eps zero_le_one (fun x t => ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), b4dUdx κ φ H dH x t α β)
    (hIα_U.mono (by rintro q ⟨hqx, _⟩; exact ⟨hqx, trivial⟩))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [swap_rect_sf hle_eps Real.pi_pos.le (fun x α => ∫ β in (0 : ℝ)..(2 * Real.pi), b4dUdx κ φ H dH x t α β)
    (hIβ_U.comp ((continuous_fst.prodMk (continuous_const (y := t))).prodMk continuous_snd).continuousOn
      (by rintro q ⟨hqx, _⟩; exact ⟨⟨hqx, trivial⟩, trivial⟩))]
  refine intervalIntegral.integral_congr fun α _ => ?_
  rw [swap_rect_sf hle_eps (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (fun x β => b4dUdx κ φ H dH x t α β)
    (hdUdx_cont.comp (((continuous_fst.prodMk (continuous_const (y := t))).prodMk (continuous_const (y := α))).prodMk continuous_snd).continuousOn
      (by rintro q ⟨hqx, _⟩; exact ⟨⟨⟨hqx, trivial⟩, trivial⟩, trivial⟩))]
  refine intervalIntegral.integral_congr fun β _ => ?_
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle_eps ?_ (fun x hx => hUx_d x ⟨hx.1.le, hx.2.le⟩ t α β) ?_
  · unfold b4Ux
    exact (continuous_const.mul ((((continuous_const.mul hA_cont).mul
      (hhB_cont.comp (((continuous_id.prodMk (continuous_const (y := t))).prodMk (continuous_const (y := α))).prodMk (continuous_const (y := β))))).mul continuous_const))).continuousOn
  · exact (hdUdx_cont.comp (((continuous_id.prodMk (continuous_const (y := t))).prodMk (continuous_const (y := α))).prodMk (continuous_const (y := β))).continuousOn
      fun x hx => ⟨⟨⟨hx, trivial⟩, trivial⟩, trivial⟩).intervalIntegrable_of_Icc hle_eps

private lemma b4_int_V_eq (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont : Continuous H) (hdH_cont : ∀ k, Continuous (dH k))
    (hH_comp : ∀ (γ : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t₀ : ℝ),
      (∀ k, Continuous (fun s => γ s k)) → (∀ k, HasDerivAt (fun s => γ s k) (v k) t₀) →
      HasDerivAt (fun s => H (γ s)) (∑ k : Fin 4, dH k (γ t₀) * v k) t₀)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      b4dVtdt κ φ H dH x t α β) =
    ∫ x in (-1 + ε)..(1 - ε), ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin α *
        ((x - su2MeanCos κ) * Real.cos φ + Real.sqrt (1 - x ^ 2) * Real.cos α * Real.sin φ) * H (pB4 x 1 α β) := by
  have hle_eps : -1 + ε ≤ 1 - ε := by linarith [hε.2]
  have h1mx_pos : ∀ x ∈ Icc (-1 + ε) (1 - ε), 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2, hε.1]
  have hdVtdt_cont := b4dVtdt_continuous κ φ H dH hH_cont hdH_cont
  let Vt : ℝ → ℝ → ℝ → ℝ → ℝ := fun x t α β =>
    Real.cos φ * (t ^ 3 * Real.sqrt (1 - x ^ 2) * (x - su2MeanCos κ) * Real.exp (κ * x) * H (pB4 x t α β) * Real.sin α) +
    Real.sin φ * (Real.exp (κ * x) * (1 - x ^ 2) * t ^ 2 * Real.sin α * Real.cos α * H (pB4 x t α β))
  have hVt_d : ∀ x t α β, HasDerivAt (fun s => Vt x s α β) (b4dVtdt κ φ H dH x t α β) t := by
    intro x t α β
    have hpB_d := hH_comp (fun s => pB4 x s α β)
      ![0, Real.sqrt (1 - x ^ 2) * Real.cos α,
          Real.sqrt (1 - x ^ 2) * Real.sin α * Real.cos β,
          Real.sqrt (1 - x ^ 2) * Real.sin α * Real.sin β] t
      (fun k => (continuous_apply k).comp
        (continuous_pB4.comp ((((continuous_const (y := x)).prodMk continuous_id).prodMk (continuous_const (y := α))).prodMk (continuous_const (y := β)))))
      (fun k => by
        fin_cases k
        · change HasDerivAt (fun _ => x) 0 t; exact hasDerivAt_const t x
        · change HasDerivAt (fun s => s * Real.sqrt (1 - x ^ 2) * Real.cos α) (Real.sqrt (1 - x ^ 2) * Real.cos α) t
          convert (((hasDerivAt_id' t).mul_const (Real.sqrt (1 - x ^ 2))).mul_const (Real.cos α)) using 1; ring
        · change HasDerivAt (fun s => s * Real.sqrt (1 - x ^ 2) * Real.sin α * Real.cos β) (Real.sqrt (1 - x ^ 2) * Real.sin α * Real.cos β) t
          convert ((((hasDerivAt_id' t).mul_const (Real.sqrt (1 - x ^ 2))).mul_const (Real.sin α)).mul_const (Real.cos β)) using 1; ring
        · change HasDerivAt (fun s => s * Real.sqrt (1 - x ^ 2) * Real.sin α * Real.sin β) (Real.sqrt (1 - x ^ 2) * Real.sin α * Real.sin β) t
          convert ((((hasDerivAt_id' t).mul_const (Real.sqrt (1 - x ^ 2))).mul_const (Real.sin α)).mul_const (Real.sin β)) using 1; ring)
    have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
      · funext s; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    have ht3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
      convert ht2.mul (hasDerivAt_id t) using 1
      · funext s; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    have hd1 := ((((ht3.mul_const (Real.sqrt (1 - x ^ 2))).mul_const (x - su2MeanCos κ)).mul_const (Real.exp (κ * x))).mul hpB_d).mul_const (Real.sin α) |>.const_mul (Real.cos φ)
    have hd2 := ((((ht2.const_mul (Real.exp (κ * x) * (1 - x ^ 2))).mul_const (Real.sin α)).mul_const (Real.cos α)).mul hpB_d).const_mul (Real.sin φ)
    dsimp only [Vt]; unfold b4dVtdt
    convert hd1.add hd2 using 1
    rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hle_eps] at hx
  have hIβ := cont_int_param 0 (2 * Real.pi) (fun (p : ℝ × ℝ) (β : ℝ) => b4dVtdt κ φ H dH x p.1 p.2 β)
    (hdVtdt_cont.comp ((((continuous_const (y := x)).prodMk (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  rw [swap_rect_sf zero_le_one Real.pi_pos.le (fun t α => ∫ β in (0 : ℝ)..(2 * Real.pi), b4dVtdt κ φ H dH x t α β) hIβ.continuousOn]
  refine intervalIntegral.integral_congr fun α _ => ?_
  rw [swap_rect_sf zero_le_one (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (fun t β => b4dVtdt κ φ H dH x t α β)
    (hdVtdt_cont.comp ((((continuous_const (y := x)).prodMk continuous_fst).prodMk (continuous_const (y := α))).prodMk continuous_snd)).continuousOn]
  refine intervalIntegral.integral_congr fun β _ => ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hVt_d x t α β)
    ((hdVtdt_cont.comp ((((continuous_const (y := x)).prodMk continuous_id).prodMk (continuous_const (y := α))).prodMk (continuous_const (y := β)))).intervalIntegrable _ _)]
  have h0 : Vt x 0 α β = 0 := by simp [Vt]
  rw [h0, sub_zero]; dsimp only [Vt]
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (h1mx_pos x hx).le
  ring_nf; rw [hsq]; ring

private lemma b4_int_W_eq (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont : Continuous H) (hdH_cont : ∀ k, Continuous (dH k))
    (hH_comp : ∀ (γ : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t₀ : ℝ),
      (∀ k, Continuous (fun s => γ s k)) → (∀ k, HasDerivAt (fun s => γ s k) (v k) t₀) →
      HasDerivAt (fun s => H (γ s)) (∑ k : Fin 4, dH k (γ t₀) * v k) t₀)
    (ε : ℝ) :
    (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      b4dWdα κ φ H dH x t α β) = 0 := by
  have hdWdα_cont := b4dWdα_continuous κ φ H dH hH_cont hdH_cont
  let Wα : ℝ → ℝ → ℝ → ℝ → ℝ := fun x t α β =>
    Real.sin φ * (-(Real.exp (κ * x) * (1 - x ^ 2) * t * Real.sin α ^ 2 * H (pB4 x t α β)))
  have hWα_d : ∀ x t α β, HasDerivAt (fun s => Wα x t s β) (b4dWdα κ φ H dH x t α β) α := by
    intro x t α β
    have hpB_d := hH_comp (fun s => pB4 x t s β)
      ![0, -(t * Real.sqrt (1 - x ^ 2) * Real.sin α),
          t * Real.sqrt (1 - x ^ 2) * Real.cos α * Real.cos β,
          t * Real.sqrt (1 - x ^ 2) * Real.cos α * Real.sin β] α
      (fun k => (continuous_apply k).comp
        (continuous_pB4.comp ((((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk continuous_id).prodMk (continuous_const (y := β)))))
      (fun k => by
        fin_cases k
        · change HasDerivAt (fun _ => x) 0 α; exact hasDerivAt_const α x
        · change HasDerivAt (fun s => t * Real.sqrt (1 - x ^ 2) * Real.cos s) (-(t * Real.sqrt (1 - x ^ 2) * Real.sin α)) α
          convert ((Real.hasDerivAt_cos α).const_mul (t * Real.sqrt (1 - x ^ 2))) using 1; ring
        · change HasDerivAt (fun s => t * Real.sqrt (1 - x ^ 2) * Real.sin s * Real.cos β) (t * Real.sqrt (1 - x ^ 2) * Real.cos α * Real.cos β) α
          exact (((Real.hasDerivAt_sin α).const_mul (t * Real.sqrt (1 - x ^ 2))).mul_const (Real.cos β))
        · change HasDerivAt (fun s => t * Real.sqrt (1 - x ^ 2) * Real.sin s * Real.sin β) (t * Real.sqrt (1 - x ^ 2) * Real.cos α * Real.sin β) α
          exact (((Real.hasDerivAt_sin α).const_mul (t * Real.sqrt (1 - x ^ 2))).mul_const (Real.sin β)))
    have hs2 : HasDerivAt (fun s : ℝ => Real.sin s ^ 2) (2 * Real.sin α * Real.cos α) α := by
      convert (Real.hasDerivAt_sin α).mul (Real.hasDerivAt_sin α) using 1
      · funext s; simp only [Pi.mul_apply]; ring
      · ring
    dsimp only [Wα]; unfold b4dWdα
    convert (((hs2.const_mul (Real.exp (κ * x) * (1 - x ^ 2) * t)).mul hpB_d).neg).const_mul (Real.sin φ) using 1
    rw [Fin.sum_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h0 : ∀ x t, (∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), b4dWdα κ φ H dH x t α β) = 0 := fun x t => by
    rw [swap_rect_sf Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (fun α β => b4dWdα κ φ H dH x t α β)
      (hdWdα_cont.comp ((((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk continuous_fst).prodMk continuous_snd)).continuousOn]
    have hβ0 : ∀ β, (∫ α in (0 : ℝ)..Real.pi, b4dWdα κ φ H dH x t α β) = 0 := fun β => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hWα_d x t α β)
        ((hdWdα_cont.comp ((((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk continuous_id).prodMk (continuous_const (y := β)))).intervalIntegrable _ _)]
      simp [Wα]
    simp [hβ0]
  simp [h0]

private lemma b4_int_U_bd (κ φ : ℝ) (H : (Fin 4 → ℝ) → ℝ) (hH_cont : Continuous H)
    {Mh : ℝ} (hMh : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) Real.pi,
      ∀ β ∈ Icc (0 : ℝ) (2 * Real.pi), |H (pB4 x t α β)| ≤ Mh)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    |∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)| ≤
    (4 * Real.pi / 3) * Mh * (|su2StreamA κ (1 - ε)| + |su2StreamA κ (-1 + ε)|) := by
  have hhB_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => H (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) := hH_cont.comp continuous_pB4
  have hMh_nn : 0 ≤ Mh := le_trans (abs_nonneg _) (hMh 0 (by norm_num) 0 (by norm_num) 0 ⟨le_rfl, Real.pi_pos.le⟩ 0 ⟨le_rfl, by positivity⟩)
  set B_u : ℝ := Mh * (|su2StreamA κ (1 - ε)| + |su2StreamA κ (-1 + ε)|)
  have hpt_U : ∀ t ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) Real.pi, ∀ β ∈ Icc (0 : ℝ) (2 * Real.pi),
      |b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β| ≤ B_u * (t ^ 2 * Real.sin α) := fun t ht α hα β hβ => by
    unfold b4Ux
    have h1 := hMh (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩ t ht α hα β hβ
    have h2 := hMh (-1 + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩ t ht α hα β hβ
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc hα
    calc |Real.cos φ * (t ^ 2 * su2StreamA κ (1 - ε) * H (pB4 (1 - ε) t α β) * Real.sin α) -
          Real.cos φ * (t ^ 2 * su2StreamA κ (-1 + ε) * H (pB4 (-1 + ε) t α β) * Real.sin α)|
        ≤ |Real.cos φ * (t ^ 2 * su2StreamA κ (1 - ε) * H (pB4 (1 - ε) t α β) * Real.sin α)| +
          |Real.cos φ * (t ^ 2 * su2StreamA κ (-1 + ε) * H (pB4 (-1 + ε) t α β) * Real.sin α)| := abs_sub _ _
      _ = |Real.cos φ| * (t ^ 2 * |su2StreamA κ (1 - ε)| * |H (pB4 (1 - ε) t α β)| * Real.sin α) +
          |Real.cos φ| * (t ^ 2 * |su2StreamA κ (-1 + ε)| * |H (pB4 (-1 + ε) t α β)| * Real.sin α) := by
            simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg hsin_nn]
      _ ≤ 1 * (t ^ 2 * |su2StreamA κ (1 - ε)| * Mh * Real.sin α) +
          1 * (t ^ 2 * |su2StreamA κ (-1 + ε)| * Mh * Real.sin α) :=
            add_le_add (mul_le_mul (Real.abs_cos_le_one φ) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hsin_nn) (by positivity) zero_le_one)
              (mul_le_mul (Real.abs_cos_le_one φ) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hsin_nn) (by positivity) zero_le_one)
      _ = B_u * (t ^ 2 * Real.sin α) := by dsimp only [B_u]; ring
  have hcont_U : Continuous (fun q : (ℝ × ℝ) × ℝ => b4Ux κ φ H (1 - ε) q.1.1 q.1.2 q.2 - b4Ux κ φ H (-1 + ε) q.1.1 q.1.2 q.2) := by
    have ht : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.1) := continuous_fst.comp continuous_fst
    have hα : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
    have hβ : Continuous (fun q : (ℝ × ℝ) × ℝ => q.2) := continuous_snd
    unfold b4Ux
    exact (continuous_const.mul ((((ht.pow 2).mul continuous_const).mul
        (hhB_cont.comp ((((continuous_const (y := 1 - ε)).prodMk ht).prodMk hα).prodMk hβ))).mul (Real.continuous_sin.comp hα))).sub
      (continuous_const.mul ((((ht.pow 2).mul continuous_const).mul
        (hhB_cont.comp ((((continuous_const (y := -1 + ε)).prodMk ht).prodMk hα).prodMk hβ))).mul (Real.continuous_sin.comp hα)))
  have hct : Continuous (fun t => ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)) :=
    cont_int_param 0 Real.pi (fun (t α : ℝ) => ∫ β in (0 : ℝ)..(2 * Real.pi), (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β))
      (cont_int_param 0 (2 * Real.pi) (fun (p : ℝ × ℝ) (β : ℝ) => b4Ux κ φ H (1 - ε) p.1 p.2 β - b4Ux κ φ H (-1 + ε) p.1 p.2 β) hcont_U)
  calc |∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)|
      ≤ ∫ t in (0 : ℝ)..1, |∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (4 * Real.pi * B_u) * t ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one (hct.abs.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _) fun t ht => by
            have hcα := cont_int_param 0 (2 * Real.pi) (fun (α β : ℝ) => b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)
              (hcont_U.comp (((continuous_const (y := t)).prodMk continuous_fst).prodMk continuous_snd))
            calc |∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)|
                ≤ ∫ α in (0 : ℝ)..Real.pi, |∫ β in (0 : ℝ)..(2 * Real.pi), (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)| :=
                  intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
              _ ≤ ∫ α in (0 : ℝ)..Real.pi, (2 * Real.pi * B_u * t ^ 2) * Real.sin α :=
                  intervalIntegral.integral_mono_on Real.pi_pos.le (hcα.abs.intervalIntegrable _ _)
                    ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _) fun α hα => by
                      calc |∫ β in (0 : ℝ)..(2 * Real.pi), (b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β)|
                          ≤ ∫ β in (0 : ℝ)..(2 * Real.pi), |b4Ux κ φ H (1 - ε) t α β - b4Ux κ φ H (-1 + ε) t α β| :=
                            intervalIntegral.abs_integral_le_integral_abs (by positivity)
                        _ ≤ ∫ _β in (0 : ℝ)..(2 * Real.pi), B_u * (t ^ 2 * Real.sin α) :=
                            intervalIntegral.integral_mono_on (by positivity)
                              ((hcont_U.comp (((continuous_const (y := t)).prodMk (continuous_const (y := α))).prodMk continuous_id)).abs.intervalIntegrable _ _)
                              intervalIntegrable_const (fun β hβ => hpt_U t ht α hα β hβ)
                        _ = (2 * Real.pi * B_u * t ^ 2) * Real.sin α := by
                            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
              _ = (4 * Real.pi * B_u) * t ^ 2 := by
                  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]; ring
    _ = (4 * Real.pi / 3) * Mh * (|su2StreamA κ (1 - ε)| + |su2StreamA κ (-1 + ε)|) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]; dsimp only [B_u]; norm_num; ring

private lemma b4_quad_int_add {a b : ℝ} (hab : a ≤ b)
    (F G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => F q.1.1.1 q.1.1.2 q.1.2 q.2)
      (((Icc a b ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ))
    (hG : ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => G q.1.1.1 q.1.1.2 q.1.2 q.2)
      (((Icc a b ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ)) :
    (∫ x in a..b, ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), F x t α β) +
    (∫ x in a..b, ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), G x t α β) =
    ∫ x in a..b, ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      (F x t α β + G x t α β) := by
  have hFβ := contOn_int_param (s := (Icc a b ×ˢ Set.univ) ×ˢ Set.univ) 0 (2 * Real.pi)
    (fun (p : (ℝ × ℝ) × ℝ) (β : ℝ) => F p.1.1 p.1.2 p.2 β)
    (hF.mono (by rintro q ⟨⟨⟨hqx, _⟩, _⟩, _⟩; exact ⟨⟨⟨hqx, trivial⟩, trivial⟩, trivial⟩))
  have hFα := contOn_int_param (s := Icc a b ×ˢ Set.univ) 0 Real.pi
    (fun (p : ℝ × ℝ) (α : ℝ) => ∫ β in (0 : ℝ)..(2 * Real.pi), F p.1 p.2 α β)
    (hFβ.mono (by rintro q ⟨⟨hqx, _⟩, _⟩; exact ⟨⟨hqx, trivial⟩, trivial⟩))
  have hFt := contOn_int_param (s := Icc a b) 0 1
    (fun (x t : ℝ) => ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), F x t α β)
    (hFα.mono (by rintro q ⟨hqx, _⟩; exact ⟨hqx, trivial⟩))
  have hGβ := contOn_int_param (s := (Icc a b ×ˢ Set.univ) ×ˢ Set.univ) 0 (2 * Real.pi)
    (fun (p : (ℝ × ℝ) × ℝ) (β : ℝ) => G p.1.1 p.1.2 p.2 β)
    (hG.mono (by rintro q ⟨⟨⟨hqx, _⟩, _⟩, _⟩; exact ⟨⟨⟨hqx, trivial⟩, trivial⟩, trivial⟩))
  have hGα := contOn_int_param (s := Icc a b ×ˢ Set.univ) 0 Real.pi
    (fun (p : ℝ × ℝ) (α : ℝ) => ∫ β in (0 : ℝ)..(2 * Real.pi), G p.1 p.2 α β)
    (hGβ.mono (by rintro q ⟨⟨hqx, _⟩, _⟩; exact ⟨⟨hqx, trivial⟩, trivial⟩))
  have hGt := contOn_int_param (s := Icc a b) 0 1
    (fun (x t : ℝ) => ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), G x t α β)
    (hGα.mono (by rintro q ⟨hqx, _⟩; exact ⟨hqx, trivial⟩))
  rw [← intervalIntegral.integral_add (hFt.intervalIntegrable_of_Icc hab) (hGt.intervalIntegrable_of_Icc hab)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  have hcF1 : Continuous (fun t : ℝ => ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), F x t α β) :=
    hFα.comp_continuous ((continuous_const (y := x)).prodMk continuous_id) fun _ => ⟨hx, trivial⟩
  have hcG1 : Continuous (fun t : ℝ => ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), G x t α β) :=
    hGα.comp_continuous ((continuous_const (y := x)).prodMk continuous_id) fun _ => ⟨hx, trivial⟩
  rw [← intervalIntegral.integral_add (hcF1.intervalIntegrable _ _) (hcG1.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hcF2 : Continuous (fun α : ℝ => ∫ β in (0 : ℝ)..(2 * Real.pi), F x t α β) :=
    hFβ.comp_continuous (((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk continuous_id)
      fun _ => ⟨⟨hx, trivial⟩, trivial⟩
  have hcG2 : Continuous (fun α : ℝ => ∫ β in (0 : ℝ)..(2 * Real.pi), G x t α β) :=
    hGβ.comp_continuous (((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk continuous_id)
      fun _ => ⟨⟨hx, trivial⟩, trivial⟩
  rw [← intervalIntegral.integral_add (hcF2.intervalIntegrable _ _) (hcG2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun α _ => ?_
  have hcF3 : Continuous (fun β : ℝ => F x t α β) :=
    hF.comp_continuous ((((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk (continuous_const (y := α))).prodMk continuous_id)
      fun _ => ⟨⟨⟨hx, trivial⟩, trivial⟩, trivial⟩
  have hcG3 : Continuous (fun β : ℝ => G x t α β) :=
    hG.comp_continuous ((((continuous_const (y := x)).prodMk (continuous_const (y := t))).prodMk (continuous_const (y := α))).prodMk continuous_id)
      fun _ => ⟨⟨⟨hx, trivial⟩, trivial⟩, trivial⟩
  exact (intervalIntegral.integral_add (hcF3.intervalIntegrable _ _) (hcG3.intervalIntegrable _ _)).symm

/-- Exact `B⁴` pure-rectangle divergence bound for ANY `C¹` 1-Lipschitz function `(H, dH)` on `ℝ⁴`! -/
private lemma b4_rect_divergence_eps_bound {κ : ℝ} (hκ : 0 < κ) (φ : ℝ)
    (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont : Continuous H) (hdH_cont : ∀ k, Continuous (dH k))
    (hdH_norm : ∀ p, qnormSq (fun k => dH k p) ≤ 1)
    (hH_comp : ∀ (γ : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t₀ : ℝ),
      (∀ k, Continuous (fun s => γ s k)) → (∀ k, HasDerivAt (fun s => γ s k) (v k) t₀) →
      HasDerivAt (fun s => H (γ s)) (∑ k : Fin 4, dH k (γ t₀) * v k) t₀)
    {Mh : ℝ} (hMh : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) Real.pi,
      ∀ β ∈ Icc (0 : ℝ) (2 * Real.pi), |H (pB4 x t α β)| ≤ Mh)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    |∫ x in (-1 + ε)..(1 - ε), ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin α *
        ((x - su2MeanCos κ) * Real.cos φ + Real.sqrt (1 - x ^ 2) * Real.cos α * Real.sin φ) *
        H (pB4 x 1 α β)| ≤
    (4 * Real.pi / 3) * Mh * (|su2StreamA κ (1 - ε)| + |su2StreamA κ (-1 + ε)|) +
      4 * Real.pi * su2Z1 κ * su2CPerp κ := by
  have hle_eps : -1 + ε ≤ 1 - ε := by linarith [hε.2]
  have h1mx_pos : ∀ x ∈ Icc (-1 + ε) (1 - ε), 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2, hε.1]
  have hdUdx_cont := b4dUdx_continuousOn κ φ H dH hH_cont hdH_cont hε
  have hdVtdt_cont := (b4dVtdt_continuous κ φ H dH hH_cont hdH_cont).continuousOn
    (s := (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ))
  have hdWdα_cont := (b4dWdα_continuous κ φ H dH hH_cont hdH_cont).continuousOn
    (s := (((Icc (-1 + ε) (1 - ε) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ))
  have hdiv_sum_eq :
      (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
        t ^ 2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.sin α *
          (∑ k : Fin 4, dH k (pB4 x t α β) *
            su2BeckmannField κ φ (pB4 x t α β 0) (pB4 x t α β 1) (pB4 x t α β 2) (pB4 x t α β 3) k)) =
      (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), b4dUdx κ φ H dH x t α β) +
      (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), b4dVtdt κ φ H dH x t α β) +
      (∫ x in (-1 + ε)..(1 - ε), ∫ t in (0 : ℝ)..1, ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi), b4dWdα κ φ H dH x t α β) := by
    rw [b4_quad_int_add hle_eps (b4dUdx κ φ H dH) (b4dVtdt κ φ H dH) hdUdx_cont hdVtdt_cont,
        b4_quad_int_add hle_eps (fun x t α β => b4dUdx κ φ H dH x t α β + b4dVtdt κ φ H dH x t α β)
          (b4dWdα κ φ H dH) (hdUdx_cont.add hdVtdt_cont) hdWdα_cont]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle_eps] at hx
    refine intervalIntegral.integral_congr fun t _ => ?_
    refine intervalIntegral.integral_congr fun α _ => ?_
    refine intervalIntegral.integral_congr fun β _ => ?_
    have hid := b4_div_pointwise_identity (κ := κ) (h1mx_pos x hx) φ t α β
      (H (pB4 x t α β)) (dH 0 (pB4 x t α β)) (dH 1 (pB4 x t α β)) (dH 2 (pB4 x t α β)) (dH 3 (pB4 x t α β))
    unfold b4dUdx b4dVtdt b4dWdα; rw [Fin.sum_univ_four]; unfold su2BeckmannField
    simp only [pB4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact hid.symm
  rw [b4_int_U_eq κ φ H dH hH_cont hdH_cont hH_comp hε,
      b4_int_V_eq κ φ H dH hH_cont hdH_cont hH_comp hε,
      b4_int_W_eq κ φ H dH hH_cont hdH_cont hH_comp ε, add_zero] at hdiv_sum_eq
  have hdiv_bd := b4_rect_div_bulk_le hκ φ dH hdH_cont hdH_norm hε
  have hU_bd := b4_int_U_bd κ φ H hH_cont hMh hε
  have hrearr := eq_sub_of_add_eq' hdiv_sum_eq.symm
  rw [hrearr]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 4 * Real.pi * su2Z1 κ * su2CPerp κ +
          (4 * Real.pi / 3) * Mh * (|su2StreamA κ (1 - ε)| + |su2StreamA κ (-1 + ε)|) :=
          add_le_add hdiv_bd hU_bd
    _ = _ := add_comm _ _

/-- Exact `B⁴` Beckmann covariance bound for ANY smooth 1-Lipschitz function `(H, dH)` on `ℝ⁴` under `κ e₀`:
`|Cov_{κ e₀}(H, u₀ cos φ + u₁ sin φ)| ≤ su2CPerp κ < 1 / 4`! -/
private lemma su2_cov_smooth_b4_le_cperp {κ : ℝ} (hκ : 0 < κ) (φ : ℝ)
    (H : (Fin 4 → ℝ) → ℝ) (dH : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hH_cont_r4 : Continuous H) (hdH_cont : ∀ k, Continuous (dH k))
    (hdH_norm : ∀ p, qnormSq (fun k => dH k p) ≤ 1)
    (hH_comp : ∀ (γ : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t₀ : ℝ),
      (∀ k, Continuous (fun s => γ s k)) → (∀ k, HasDerivAt (fun s => γ s k) (v k) t₀) →
      HasDerivAt (fun s => H (γ s)) (∑ k : Fin 4, dH k (γ t₀) * v k) t₀) :
    let V : Fin 4 → ℝ := fun k => κ * e0Vec k
    let Hs : SU2 → ℝ := fun u => H u.1
    |su2Expect V (fun u => (Hs u - su2Expect V Hs) *
        ((u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) -
          su2Expect V (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)))| ≤ su2CPerp κ := by
  intro V Hs
  have hH_cont : Continuous Hs := hH_cont_r4.comp continuous_subtypeVal
  have hhB_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => H (pB4 q.1.1.1 q.1.1.2 q.1.2 q.2)) :=
    hH_cont_r4.comp continuous_pB4
  have hZ1_pos : 0 < su2Z1 κ := su2Z1_pos κ
  have hZ_eq : su2Z V = (2 / Real.pi) * su2Z1 κ := su2Z_e0_eq_su2Z1 κ
  have hZ_pos : 0 < su2Z V := by rw [hZ_eq]; positivity
  set m : ℝ := su2MeanCos κ
  have hEu0 : su2Expect V (fun v => v.1 0) = m := su2Mean_eq_su2MeanCos κ
  have hEu1 : su2Expect V (fun v => v.1 1) = 0 := by
    unfold su2Expect; rw [div_eq_zero_iff]; left
    rw [su2Haar_sph_eq (show Continuous (fun u : SU2 => u.1 1 * Real.exp (qdot u.1 V)) from
      (continuous_su2_coord_sf 1).mul (continuous_qdot_su2_sf V).rexp)]
    unfold sphInt
    have hdot : ∀ θ α β, qdot (su2Sph θ α β).1 V = κ * Real.cos θ := fun θ α β => by unfold qdot su2Sph V e0Vec; simp; ring
    have hu1 : ∀ θ α β, (su2Sph θ α β).1 1 = Real.sin θ * Real.cos α := fun _ _ _ => rfl
    simp_rw [hdot, hu1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hα0 : ∀ θ, ∫ α in (0 : ℝ)..Real.pi, Real.sin α * (2 * Real.pi * (Real.sin θ * Real.cos α * Real.exp (κ * Real.cos θ))) = 0 := fun θ => by
      have hrew : (fun α => Real.sin α * (2 * Real.pi * (Real.sin θ * Real.cos α * Real.exp (κ * Real.cos θ)))) =
          fun α => (2 * Real.pi * Real.sin θ * Real.exp (κ * Real.cos θ)) * (Real.sin α * Real.cos α) := by funext α; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_sin_mul_cos_pi, mul_zero]
    simp [hα0]
  have hEw : su2Expect V (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ) = m * Real.cos φ := by
    unfold su2Expect at hEu0 hEu1 ⊢
    have hi0 : Integrable (fun v : SU2 => v.1 0 * Real.cos φ * Real.exp (qdot v.1 V)) su2Haar :=
      (((continuous_su2_coord_sf 0).mul continuous_const).mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun v : SU2 => v.1 1 * Real.sin φ * Real.exp (qdot v.1 V)) su2Haar :=
      (((continuous_su2_coord_sf 1).mul continuous_const).mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun v : SU2 => (v.1 0 * Real.cos φ + v.1 1 * Real.sin φ) * Real.exp (qdot v.1 V)) =
        fun v => v.1 0 * Real.cos φ * Real.exp (qdot v.1 V) + v.1 1 * Real.sin φ * Real.exp (qdot v.1 V) := by funext v; ring
    rw [hpt, integral_add hi0 hi1,
      show (fun v : SU2 => v.1 0 * Real.cos φ * Real.exp (qdot v.1 V)) = fun v => Real.cos φ * (v.1 0 * Real.exp (qdot v.1 V)) by funext v; ring,
      show (fun v : SU2 => v.1 1 * Real.sin φ * Real.exp (qdot v.1 V)) = fun v => Real.sin φ * (v.1 1 * Real.exp (qdot v.1 V)) by funext v; ring,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, add_div, mul_div_assoc, mul_div_assoc, hEu0, hEu1]
    ring
  set covVal : ℝ := su2Expect V (fun u => (Hs u - su2Expect V Hs) *
    ((u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) - su2Expect V (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)))
  let bdryInt : ℝ → ℝ := fun x =>
    ∫ α in (0 : ℝ)..Real.pi, ∫ β in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) * Real.sin α *
        ((x - m) * Real.cos φ + Real.sqrt (1 - x ^ 2) * Real.cos α * Real.sin φ) * H (pB4 x 1 α β)
  have hbdryInt_cont : Continuous bdryInt := by
    have hx : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.1) := continuous_fst.comp continuous_fst
    have hα : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
    have hβ : Continuous (fun q : (ℝ × ℝ) × ℝ => q.2) := continuous_snd
    have hh1 : Continuous (fun q : (ℝ × ℝ) × ℝ => H (pB4 q.1.1 1 q.1.2 q.2)) :=
      hhB_cont.comp (((hx.prodMk (continuous_const (y := (1 : ℝ)))).prodMk hα).prodMk hβ)
    exact cont_int_param 0 Real.pi _ (cont_int_param 0 (2 * Real.pi)
      (fun (p : ℝ × ℝ) (β : ℝ) => Real.sqrt (1 - p.1 ^ 2) * Real.exp (κ * p.1) * Real.sin p.2 *
        ((p.1 - m) * Real.cos φ + Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2 * Real.sin φ) * H (pB4 p.1 1 p.2 β))
      ((((((continuous_const.sub (hx.pow 2)).sqrt).mul ((continuous_const.mul hx).rexp)).mul (Real.continuous_sin.comp hα)).mul
        (((hx.sub continuous_const).mul continuous_const).add
          ((((continuous_const.sub (hx.pow 2)).sqrt).mul (Real.continuous_cos.comp hα)).mul continuous_const))).mul hh1))
  have hcov_eq_int : 4 * Real.pi * su2Z1 κ * covVal = ∫ x in (-1 : ℝ)..1, bdryInt x := by
    have hcov_drop : covVal * su2Z V =
        ∫ u : SU2, Hs u * ((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V) ∂su2Haar := by
      dsimp only [covVal]; rw [hEw]
      have hdiv : su2Expect V (fun u => (Hs u - su2Expect V Hs) * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ - m * Real.cos φ)) * su2Z V =
          ∫ u : SU2, (Hs u - su2Expect V Hs) * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ - m * Real.cos φ) * Real.exp (qdot u.1 V) ∂su2Haar := by
        unfold su2Expect; exact div_mul_cancel₀ _ hZ_pos.ne'
      rw [hdiv]
      have hsub_pt : (fun u : SU2 => (Hs u - su2Expect V Hs) * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ - m * Real.cos φ) * Real.exp (qdot u.1 V)) =
          fun u => Hs u * ((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V) -
            su2Expect V Hs * (((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V)) := by funext u; ring
      have hi1 : Integrable (fun u : SU2 => Hs u * ((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V)) su2Haar :=
        ((hH_cont.mul ((((continuous_su2_coord_sf 0).sub continuous_const).mul continuous_const).add
          ((continuous_su2_coord_sf 1).mul continuous_const))).mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => su2Expect V Hs * (((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V))) su2Haar :=
        (continuous_const.mul (((((continuous_su2_coord_sf 0).sub continuous_const).mul continuous_const).add
          ((continuous_su2_coord_sf 1).mul continuous_const)).mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hsub_pt, integral_sub hi1 hi2, MeasureTheory.integral_const_mul]
      have hzero : ∫ u : SU2, ((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V) ∂su2Haar = 0 := by
        have h1 : (fun u : SU2 => ((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V)) =
            fun u => (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V) - (m * Real.cos φ) * Real.exp (qdot u.1 V) := by funext u; ring
        have hia : Integrable (fun u : SU2 => (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V)) su2Haar :=
          ((((continuous_su2_coord_sf 0).mul continuous_const).add ((continuous_su2_coord_sf 1).mul continuous_const)).mul
            (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hib : Integrable (fun u : SU2 => (m * Real.cos φ) * Real.exp (qdot u.1 V)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [h1, integral_sub hia hib, MeasureTheory.integral_const_mul]
        have heq_w : ∫ u : SU2, (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V) ∂su2Haar = m * Real.cos φ * su2Z V :=
          (div_eq_iff hZ_pos.ne').mp hEw
        rw [heq_w]; unfold su2Z; ring
      rw [hzero, mul_zero, sub_zero]
    have hmul_eq : 4 * Real.pi * su2Z1 κ * covVal = 2 * Real.pi ^ 2 * (covVal * su2Z V) := by
      rw [hZ_eq]; field_simp [Real.pi_ne_zero]; ring
    rw [hmul_eq, hcov_drop, su2Haar_sph_eq
      (show Continuous (fun u : SU2 => Hs u * ((u.1 0 - m) * Real.cos φ + u.1 1 * Real.sin φ) * Real.exp (qdot u.1 V)) from
        (hH_cont.mul ((((continuous_su2_coord_sf 0).sub continuous_const).mul continuous_const).add
          ((continuous_su2_coord_sf 1).mul continuous_const))).mul (continuous_qdot_su2_sf V).rexp)]
    unfold sphInt
    rw [← mul_assoc, mul_one_div_cancel (by positivity : (2 * Real.pi ^ 2 : ℝ) ≠ 0), one_mul]
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi) (g := bdryInt) (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop : Continuous _).continuousOn hbdryInt_cont
    simp only [Function.comp_def, Real.cos_zero, Real.cos_pi] at hsub
    rw [intervalIntegral.integral_symm (-1) 1] at hsub
    have hmatch : (∫ θ in (0 : ℝ)..Real.pi, bdryInt (Real.cos θ) * -Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
          ∫ β in (0 : ℝ)..(2 * Real.pi),
            Hs (su2Sph θ α β) * (((su2Sph θ α β).1 0 - m) * Real.cos φ + (su2Sph θ α β).1 1 * Real.sin φ) *
              Real.exp (qdot (su2Sph θ α β).1 V)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
        rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
      dsimp only [bdryInt]
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun β _ => ?_
      have hp_eq : pB4 (Real.cos θ) 1 α β = (su2Sph θ α β).1 := by funext j; fin_cases j <;> simp [pB4, su2Sph, hsq]
      have hdot : qdot (su2Sph θ α β).1 V = κ * Real.cos θ := by unfold qdot su2Sph V e0Vec; simp; ring
      have hu0 : (su2Sph θ α β).1 0 = Real.cos θ := rfl
      have hu1 : (su2Sph θ α β).1 1 = Real.sin θ * Real.cos α := rfl
      dsimp only [Hs]; rw [hp_eq, hdot, hu0, hu1, hsq]; ring
    rw [hmatch] at hsub; linarith
  obtain ⟨pM, _, hpM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_isMaxOn
    ((((nonempty_Icc.mpr (by norm_num)).prod (nonempty_Icc.mpr zero_le_one)).prod
      (nonempty_Icc.mpr Real.pi_pos.le)).prod (nonempty_Icc.mpr (by positivity)))
    hhB_cont.abs.continuousOn
  set Mh : ℝ := |H (pB4 pM.1.1.1 pM.1.1.2 pM.1.2 pM.2)|
  have hlim_lhs : Tendsto (fun ε : ℝ => |∫ x in (-1 + ε)..(1 - ε), bdryInt x|) (𝓝[>] 0) (nhds |∫ x in (-1 : ℝ)..1, bdryInt x|) := by
    have hc_prim : Continuous (fun u : ℝ => ∫ x in (-1 : ℝ)..u, bdryInt x) :=
      intervalIntegral.continuous_primitive (fun a b => hbdryInt_cont.intervalIntegrable a b) (-1)
    have hsplit : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |∫ x in (-1 + ε)..(1 - ε), bdryInt x| =
        |(∫ x in (-1 : ℝ)..(1 - ε), bdryInt x) - (∫ x in (-1 : ℝ)..(-1 + ε), bdryInt x)| := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε _
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hbdryInt_cont.intervalIntegrable (μ := volume) (-1) (-1 + ε))
        (hbdryInt_cont.intervalIntegrable (μ := volume) (-1 + ε) (1 - ε))
      congr 1; linarith
    refine Filter.Tendsto.congr' (EventuallyEq.symm hsplit) ?_
    have h1 : Tendsto (fun ε : ℝ => ∫ x in (-1 : ℝ)..(1 - ε), bdryInt x) (𝓝[>] 0) (nhds (∫ x in (-1 : ℝ)..1, bdryInt x)) := by
      have hc : ContinuousAt (fun ε : ℝ => ∫ x in (-1 : ℝ)..(1 - ε), bdryInt x) 0 :=
        (hc_prim.comp ((continuous_const (y := (1 : ℝ))).sub continuous_id)).continuousAt
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [show (∫ x in (-1 : ℝ)..(1 - (0 : ℝ)), bdryInt x) = ∫ x in (-1 : ℝ)..1, bdryInt x by norm_num] at ht
    have h2 : Tendsto (fun ε : ℝ => ∫ x in (-1 : ℝ)..(-1 + ε), bdryInt x) (𝓝[>] 0) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ => ∫ x in (-1 : ℝ)..(-1 + ε), bdryInt x) 0 :=
        (hc_prim.comp ((continuous_const (y := (-1 : ℝ))).add continuous_id)).continuousAt
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [show (∫ x in (-1 : ℝ)..(-1 + (0 : ℝ)), bdryInt x) = 0 by rw [add_zero, intervalIntegral.integral_same]] at ht
    simpa using (h1.sub h2).abs
  have hA_cont : Continuous (su2StreamA κ) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_su2StreamA κ s).continuousAt
  have hlim_rhs : Tendsto (fun ε : ℝ =>
      (4 * Real.pi / 3) * Mh * (|su2StreamA κ (1 - ε)| + |su2StreamA κ (-1 + ε)|) + 4 * Real.pi * su2Z1 κ * su2CPerp κ)
      (𝓝[>] 0) (nhds (4 * Real.pi * su2Z1 κ * su2CPerp κ)) := by
    have h1 : Tendsto (fun ε : ℝ => |su2StreamA κ (1 - ε)|) (𝓝[>] 0) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ => |su2StreamA κ (1 - ε)|) 0 :=
        ((hA_cont.comp ((continuous_const (y := (1 : ℝ))).sub continuous_id)).abs).continuousAt
      simpa [su2StreamA_one] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h2 : Tendsto (fun ε : ℝ => |su2StreamA κ (-1 + ε)|) (𝓝[>] 0) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ => |su2StreamA κ (-1 + ε)|) 0 :=
        ((hA_cont.comp ((continuous_const (y := (-1 : ℝ))).add continuous_id)).abs).continuousAt
      simpa [su2StreamA_neg_one] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using ((h1.add h2).const_mul ((4 * Real.pi / 3) * Mh)).add tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun ε hε =>
      b4_rect_divergence_eps_bound hκ φ H dH hH_cont_r4 hdH_cont hdH_norm hH_comp
        (fun x hx t ht α hα β hβ =>
          hpM (show (((x, t), α), β) ∈ ((Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
            from ⟨⟨⟨hx, ht⟩, hα⟩, hβ⟩)) hε)
  rw [← hcov_eq_int, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * su2Z1 κ)] at hle
  exact le_of_mul_le_mul_left hle (by positivity)

private lemma su2_cov_molli4_b4_le_cperp {κ : ℝ} (hκ : 0 < κ) (φ : ℝ)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) {σ : ℝ} (hσ : 0 < σ) :
    let V : Fin 4 → ℝ := fun k => κ * e0Vec k
    let H : SU2 → ℝ := fun u => molli4 f σ u.1
    |su2Expect V (fun u => (H u - su2Expect V H) *
        ((u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) -
          su2Expect V (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)))| ≤ su2CPerp κ :=
  su2_cov_smooth_b4_le_cperp hκ φ (molli4 f σ) (fun k => molli4Deriv f σ k)
    (continuous_molli4 hf σ) (fun k => continuous_molli4Deriv hf σ k)
    (fun p => molli4Deriv_norm_sq_le_one hf hσ p)
    (fun _ _ _ hc hd => hasDerivAt_molli4_comp hf hσ hc hd)

/-- **Literal `su2Haar` All-Angle Directional Covariance Bound (`su2_boltzmann_chordal_cov_le_quarter`)**:
For EVERY field `V : Fin 4 → ℝ`, EVERY perturbation direction `W : Fin 4 → ℝ`, and EVERY chordal
1-Lipschitz `f : SU2 → ℝ`:
  `|su2Expect V (fun u => (f u - su2Expect V f) * (qdot u.1 W - su2Expect V (fun v => qdot v.1 W)))| ≤ (1 / 4) * √(qnormSq W)`. -/
theorem su2_boltzmann_chordal_cov_le_quarter (V W : Fin 4 → ℝ)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V (fun u => (f u - su2Expect V f) *
        (qdot u.1 W - su2Expect V (fun v => qdot v.1 W)))| ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq W) := by
  have hf_cont : Continuous f := continuous_of_isChordalLip1_sf hf
  by_cases hW0 : qnormSq W = 0
  · have hW_eq : W = fun _ => 0 := funext fun k => by
      have h0 : W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 = 0 := by unfold qnormSq qdot at hW0; linarith
      have w0 : W 0 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
      have w1 : W 1 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
      have w2 : W 2 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
      have w3 : W 3 = 0 := by nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
      fin_cases k <;> assumption
    subst hW_eq
    have hdot0 : ∀ v : SU2, qdot v.1 (fun _ => 0) = 0 := fun v => by unfold qdot; simp
    simp_rw [hdot0]
    have hE0 : su2Expect V (fun _ => (0 : ℝ)) = 0 := by unfold su2Expect; simp
    simp [hE0, hW0]
  have hW_pos : 0 < qnormSq W := lt_of_le_of_ne (qnormSq_nonneg W) (Ne.symm hW0)
  set rW : ℝ := Real.sqrt (qnormSq W)
  have hrW_pos : 0 < rW := Real.sqrt_pos.mpr hW_pos
  have hrW_sq : rW ^ 2 = qnormSq W := Real.sq_sqrt hW_pos.le
  by_cases hV0 : qnormSq V = 0
  · have hV_eq : V = fun _ => 0 := funext fun k => by
      have h0 : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = 0 := by unfold qnormSq qdot at hV0; linarith
      have v0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have v1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have v2 : V 2 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      have v3 : V 3 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
      fin_cases k <;> assumption
    subst hV_eq
    let qW : SU2 := ⟨fun k => W k / rW, by
      have hq : W 0 ^ 2 + W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 = rW ^ 2 := by rw [hrW_sq]; unfold qnormSq qdot; ring
      field_simp [hrW_pos.ne']; linarith⟩
    let g : SU2 → ℝ := fun u => f (u * qW)
    have hg_lip : IsChordalLip1 g := fun u v => by simpa [g, su2ChordDist_mul_right_sf] using hf (u * qW) (v * qW)
    have hg_cont : Continuous g := continuous_of_isChordalLip1_sf hg_lip
    have hZ0 : su2Z (fun _ => (0 : ℝ)) = 1 := by unfold su2Z qdot; simp
    have hdot_rot : ∀ u : SU2, qdot (u * qW).1 W = rW * u.1 0 := fun u => by
      have h1 : qdot (u * qW).1 W = rW * qdot (u * qW).1 qW.1 := by unfold qdot; dsimp only [qW]; field_simp [hrW_pos.ne']
      have h2 : qdot (u * qW).1 qW.1 = u.1 0 := by rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]; rfl
      rw [h1, h2]
    have hE0_eq : ∀ h : SU2 → ℝ, su2Expect (fun _ => (0 : ℝ)) h = ∫ u : SU2, h u ∂su2Haar := fun h => by
      unfold su2Expect; rw [hZ0, div_one]; simp [qdot]
    have hEu0_zero : ∫ u : SU2, u.1 0 ∂su2Haar = 0 := by
      have h1 := su2M1_e0_eq 0
      have h2 : (fun u : SU2 => u.1 0 * Real.exp (qdot u.1 (fun k => (0 : ℝ) * e0Vec k))) = fun u => u.1 0 := by
        funext u; simp [qdot]
      rw [h2] at h1; rw [h1]
      have hm0 : su2M1 0 = 0 := by
        unfold su2M1
        have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (f := fun x : ℝ => x * Real.sqrt (1 - x ^ 2) * Real.exp (0 * x))
        norm_num at hcomp
        have hcongr : (∫ x in (-1 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) * Real.exp (0 * x)) =
            ∫ x in (-1 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) :=
          intervalIntegral.integral_congr fun x _ => by simp
        rw [hcongr]; linarith
      rw [hm0, mul_zero]
    have hEw_zero : su2Expect (fun _ => (0 : ℝ)) (fun v => qdot v.1 W) = 0 := by
      rw [hE0_eq, ← integral_su2Haar_mul_right qW]
      simp_rw [hdot_rot, MeasureTheory.integral_const_mul, hEu0_zero, mul_zero]
    simp_rw [hEw_zero, sub_zero]
    rw [hE0_eq, ← integral_su2Haar_mul_right qW]
    simp_rw [hdot_rot]
    have hdrop : (∫ u : SU2, (g u - su2Expect (fun _ => 0) f) * (rW * u.1 0) ∂su2Haar) =
        rW * ∫ u : SU2, g u * u.1 0 ∂su2Haar := by
      have hpt : (fun u : SU2 => (g u - su2Expect (fun _ => 0) f) * (rW * u.1 0)) =
          fun u => rW * (g u * u.1 0) - (rW * su2Expect (fun _ => 0) f) * u.1 0 := by funext u; ring
      have hia : Integrable (fun u : SU2 => rW * (g u * u.1 0)) su2Haar :=
        (continuous_const.mul (hg_cont.mul (continuous_su2_coord_sf 0))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hib : Integrable (fun u : SU2 => (rW * su2Expect (fun _ => 0) f) * u.1 0) su2Haar :=
        (continuous_const.mul (continuous_su2_coord_sf 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hpt, integral_sub hia hib,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hEu0_zero, mul_zero, sub_zero]
    change |∫ u : SU2, (g u - su2Expect (fun _ => 0) f) * (rW * u.1 0) ∂su2Haar| ≤ (1 / 4 : ℝ) * rW
    rw [hdrop, abs_mul, abs_of_pos hrW_pos]
    suffices hgu : |∫ u : SU2, g u * u.1 0 ∂su2Haar| ≤ 1 / 4 by nlinarith
    rw [su2Haar_sph_eq (show Continuous (fun u : SU2 => g u * u.1 0) from hg_cont.mul (continuous_su2_coord_sf 0))]
    unfold sphInt
    have hsph_c : Continuous (fun q : (ℝ × ℝ) × ℝ => su2Sph q.1.1 q.1.2 q.2) :=
      Continuous.subtype_mk (continuous_vec4_sf
        (Real.continuous_cos.comp (continuous_fst.comp continuous_fst))
        ((Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).mul (Real.continuous_cos.comp (continuous_snd.comp continuous_fst)))
        (((Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).mul (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul (Real.continuous_cos.comp continuous_snd))
        (((Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).mul (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul (Real.continuous_sin.comp continuous_snd))) _
    have hsym : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
          ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * (su2Sph θ α β).1 0) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
          ∫ β in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ) := by
      let Fθ : ℝ → ℝ := fun θ => Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
        ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * Real.cos θ
      have hFθ_cont : Continuous Fθ :=
        (Real.continuous_sin.pow 2).mul (cont_int_param 0 Real.pi
          (fun (θ α : ℝ) => Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * Real.cos θ)
          ((Real.continuous_sin.comp continuous_snd).mul (cont_int_param 0 (2 * Real.pi)
            (fun (p : ℝ × ℝ) (β : ℝ) => g (su2Sph p.1 p.2 β) * Real.cos p.1)
            ((hg_cont.comp hsph_c).mul (Real.continuous_cos.comp (continuous_fst.comp continuous_fst))))))
      have hpi_sub : (∫ θ in (0 : ℝ)..Real.pi, Fθ (Real.pi - θ)) = ∫ θ in (0 : ℝ)..Real.pi, Fθ θ := by
        have h := intervalIntegral.integral_comp_sub_left Fθ Real.pi (a := 0) (b := Real.pi)
        simp only [sub_zero, sub_self] at h
        exact h
      have hF2 : Continuous (fun θ : ℝ => Fθ (Real.pi - θ)) :=
        hFθ_cont.comp ((continuous_const (y := Real.pi)).sub continuous_id)
      have havg : (∫ θ in (0 : ℝ)..Real.pi, Fθ θ) = ∫ θ in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * (Fθ θ + Fθ (Real.pi - θ)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hFθ_cont.intervalIntegrable _ _) (hF2.intervalIntegrable _ _), hpi_sub]; ring
      change (∫ θ in (0 : ℝ)..Real.pi, Fθ θ) = _
      rw [havg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [Fθ]; rw [Real.sin_pi_sub, Real.cos_pi_sub]
      have h1 : ∀ α, Continuous (fun β => g (su2Sph θ α β) * Real.cos θ) := fun α =>
        ((hg_cont.comp (hsph_c.comp (((continuous_const (y := θ)).prodMk (continuous_const (y := α))).prodMk continuous_id))).mul continuous_const)
      have h2 : ∀ α, Continuous (fun β => g (su2Sph (Real.pi - θ) α β) * -Real.cos θ) := fun α =>
        ((hg_cont.comp (hsph_c.comp (((continuous_const (y := Real.pi - θ)).prodMk (continuous_const (y := α))).prodMk continuous_id))).mul continuous_const)
      have hA1 : Continuous (fun α => Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * Real.cos θ) :=
        Real.continuous_sin.mul (cont_int_param 0 (2 * Real.pi) (fun α β => g (su2Sph θ α β) * Real.cos θ)
          ((hg_cont.comp (hsph_c.comp (((continuous_const (y := θ)).prodMk continuous_fst).prodMk continuous_snd))).mul continuous_const))
      have hA2 : Continuous (fun α => Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph (Real.pi - θ) α β) * -Real.cos θ) :=
        Real.continuous_sin.mul (cont_int_param 0 (2 * Real.pi) (fun α β => g (su2Sph (Real.pi - θ) α β) * -Real.cos θ)
          ((hg_cont.comp (hsph_c.comp (((continuous_const (y := Real.pi - θ)).prodMk continuous_fst).prodMk continuous_snd))).mul continuous_const))
      rw [show (1 / 2 : ℝ) * (Real.sin θ ^ 2 * (∫ α in (0 : ℝ)..Real.pi, Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * Real.cos θ) +
            Real.sin θ ^ 2 * (∫ α in (0 : ℝ)..Real.pi, Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph (Real.pi - θ) α β) * -Real.cos θ)) =
          Real.sin θ ^ 2 * ((1 / 2 : ℝ) * ((∫ α in (0 : ℝ)..Real.pi, Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * Real.cos θ) +
            (∫ α in (0 : ℝ)..Real.pi, Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph (Real.pi - θ) α β) * -Real.cos θ))) by ring]
      congr 1
      rw [← intervalIntegral.integral_add (hA1.intervalIntegrable _ _) (hA2.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [show (1 / 2 : ℝ) * (Real.sin α * (∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * Real.cos θ) +
            Real.sin α * (∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph (Real.pi - θ) α β) * -Real.cos θ)) =
          Real.sin α * ((1 / 2 : ℝ) * ((∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph θ α β) * Real.cos θ) +
            (∫ β in (0 : ℝ)..(2 * Real.pi), g (su2Sph (Real.pi - θ) α β) * -Real.cos θ))) by ring]
      congr 1
      rw [← intervalIntegral.integral_add ((h1 α).intervalIntegrable _ _) ((h2 α).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ => by ring
    rw [hsym, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi ^ 2))]
    have hpt_g : ∀ θ α β, |(1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ| ≤ Real.cos θ ^ 2 := fun θ α β => by
      have hdiff := hg_lip (su2Sph θ α β) (su2Sph (Real.pi - θ) α β)
      have hd_eq : su2ChordDist (su2Sph θ α β) (su2Sph (Real.pi - θ) α β) = 2 * |Real.cos θ| := by
        unfold su2ChordDist su2ChordSq qnormSq qdot su2Sph
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_sub, Real.cos_pi_sub]
        have hrew : (Real.cos θ - -Real.cos θ) * (Real.cos θ - -Real.cos θ) +
            (Real.sin θ * Real.cos α - Real.sin θ * Real.cos α) * (Real.sin θ * Real.cos α - Real.sin θ * Real.cos α) +
            (Real.sin θ * Real.sin α * Real.cos β - Real.sin θ * Real.sin α * Real.cos β) *
              (Real.sin θ * Real.sin α * Real.cos β - Real.sin θ * Real.sin α * Real.cos β) +
            (Real.sin θ * Real.sin α * Real.sin β - Real.sin θ * Real.sin α * Real.sin β) *
              (Real.sin θ * Real.sin α * Real.sin β - Real.sin θ * Real.sin α * Real.sin β) =
            (2 * |Real.cos θ|) ^ 2 := by rw [mul_pow, sq_abs]; ring
        rw [hrew, Real.sqrt_sq (by positivity)]
      rw [hd_eq] at hdiff
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)| * |Real.cos θ|
          ≤ (1 / 2 : ℝ) * (2 * |Real.cos θ|) * |Real.cos θ| := by nlinarith [abs_nonneg (Real.cos θ)]
        _ = Real.cos θ ^ 2 := by rw [show (1 / 2 : ℝ) * (2 * |Real.cos θ|) * |Real.cos θ| = |Real.cos θ| ^ 2 by ring, sq_abs]
    have hcont_g3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        (1 / 2 : ℝ) * (g (su2Sph q.1.1 q.1.2 q.2) - g (su2Sph (Real.pi - q.1.1) q.1.2 q.2)) * Real.cos q.1.1) :=
      (continuous_const.mul ((hg_cont.comp hsph_c).sub (hg_cont.comp (hsph_c.comp
        (((continuous_const.sub (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd))))).mul
        (Real.continuous_cos.comp (continuous_fst.comp continuous_fst))
    have hc2 : Continuous (fun p : ℝ × ℝ => Real.sin p.2 * ∫ β in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (g (su2Sph p.1 p.2 β) - g (su2Sph (Real.pi - p.1) p.2 β)) * Real.cos p.1) :=
      (Real.continuous_sin.comp continuous_snd).mul (cont_int_param 0 (2 * Real.pi)
        (fun (p : ℝ × ℝ) (β : ℝ) => (1 / 2 : ℝ) * (g (su2Sph p.1 p.2 β) - g (su2Sph (Real.pi - p.1) p.2 β)) * Real.cos p.1) hcont_g3)
    have hc1 : Continuous (fun θ : ℝ => Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
        ∫ β in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ) :=
      (Real.continuous_sin.pow 2).mul (cont_int_param 0 Real.pi
        (fun (θ α : ℝ) => Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi),
          (1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ) hc2)
    have hI_le : |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
          ∫ β in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ)| ≤
        4 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
      calc _ ≤ ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
              ∫ β in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ θ in (0 : ℝ)..Real.pi, (4 * Real.pi) * (Real.sin θ ^ 2 * Real.cos θ ^ 2) :=
            intervalIntegral.integral_mono_on Real.pi_pos.le (hc1.abs.intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
                have hα_le : |∫ α in (0 : ℝ)..Real.pi, Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi),
                    ((1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ)| ≤ 4 * Real.pi * Real.cos θ ^ 2 := by
                  calc _ ≤ ∫ α in (0 : ℝ)..Real.pi, |Real.sin α * ∫ β in (0 : ℝ)..(2 * Real.pi),
                          ((1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ)| :=
                        intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
                    _ ≤ ∫ α in (0 : ℝ)..Real.pi, (2 * Real.pi * Real.cos θ ^ 2) * Real.sin α :=
                        intervalIntegral.integral_mono_on Real.pi_pos.le
                          ((hc2.comp ((continuous_const (y := θ)).prodMk continuous_id)).abs.intervalIntegrable _ _)
                          ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _) fun α hα => by
                            rw [abs_mul, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hα)]
                            have hβ_le : |∫ β in (0 : ℝ)..(2 * Real.pi),
                                ((1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ)| ≤
                                2 * Real.pi * Real.cos θ ^ 2 := by
                              calc _ ≤ ∫ β in (0 : ℝ)..(2 * Real.pi),
                                      |(1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ| :=
                                    intervalIntegral.abs_integral_le_integral_abs (by positivity)
                                _ ≤ ∫ _β in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 :=
                                    intervalIntegral.integral_mono_on (by positivity)
                                      ((hcont_g3.comp (((continuous_const (y := θ)).prodMk (continuous_const (y := α))).prodMk continuous_id)).abs.intervalIntegrable _ _)
                                      intervalIntegrable_const (fun β _ => hpt_g θ α β)
                                _ = 2 * Real.pi * Real.cos θ ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                            nlinarith [Real.sin_nonneg_of_mem_Icc hα]
                    _ = 4 * Real.pi * Real.cos θ ^ 2 := by
                        rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi, Real.cos_zero]; ring
                nlinarith [sq_nonneg (Real.sin θ)]
        _ = 4 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ ^ 2 := intervalIntegral.integral_const_mul _ _
    have htrig : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ ^ 2) = Real.pi / 8 := by
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * Real.cos θ ^ 2) =
          ∫ θ in (0 : ℝ)..Real.pi, (1 / 8 - (1 / 8) * Real.cos (4 * θ)) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h2 := Real.sin_two_mul θ; have h3 := Real.cos_two_mul (2 * θ)
        have h4 : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
          rw [show 4 * θ = 2 * (2 * θ) by ring, h3]; linarith [Real.sin_sq_add_cos_sq (2 * θ)]
        rw [h4, h2]; ring
      rw [hcongr]
      have hF : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun s : ℝ => (1 / 8 : ℝ) * s - (1 / 32 : ℝ) * Real.sin (4 * s))
            (1 / 8 - (1 / 8) * Real.cos (4 * θ)) θ := fun θ _ => by
        have h1 : HasDerivAt (fun s : ℝ => (1 / 8 : ℝ) * s) (1 / 8) θ := by simpa using (hasDerivAt_id θ).const_mul (1 / 8 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ => (4 : ℝ) * s) 4 θ := by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
        convert h1.sub ((h2.sin).const_mul (1 / 32 : ℝ)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hs4 : Real.sin (4 * Real.pi) = 0 := by
        rw [show 4 * Real.pi = (4 : ℤ) * Real.pi by norm_num, Real.sin_int_mul_pi]
      rw [hs4]; norm_num; ring
    rw [htrig] at hI_le
    calc (1 / (2 * Real.pi ^ 2)) * |∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * ∫ α in (0 : ℝ)..Real.pi, Real.sin α *
            ∫ β in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) * (g (su2Sph θ α β) - g (su2Sph (Real.pi - θ) α β)) * Real.cos θ)|
        ≤ (1 / (2 * Real.pi ^ 2)) * (4 * Real.pi * (Real.pi / 8)) := mul_le_mul_of_nonneg_left hI_le (by positivity)
      _ = 1 / 4 := by field_simp [Real.pi_ne_zero]; ring
  -- Case 3: `qnormSq V > 0` (`κ = √(qnormSq V) > 0`): rotate `V ↦ κ e₀` and conjugate `W1 ↦ rW (cos φ, sin φ, 0, 0)`!
  have hV_pos : 0 < qnormSq V := lt_of_le_of_ne (qnormSq_nonneg V) (Ne.symm hV0)
  set κ : ℝ := Real.sqrt (qnormSq V)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hV_pos
  have hκ_sq : κ ^ 2 = qnormSq V := Real.sq_sqrt hV_pos.le
  let qV : SU2 := ⟨fun k => V k / κ, by
    have hq : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = κ ^ 2 := by rw [hκ_sq]; unfold qnormSq qdot; ring
    field_simp [hκ_pos.ne']; linarith⟩
  let W1 : Fin 4 → ℝ := SU2.qmul W qV⁻¹.1
  have hdot_W1 : ∀ u : SU2, qdot (u * qV).1 W = qdot u.1 W1 := fun u => by
    change qdot (SU2.qmul u.1 qV.1) W = qdot u.1 (SU2.qmul W (SU2.qconj qV.1))
    unfold qdot SU2.qmul SU2.qconj; ring
  have hW1_norm : qnormSq W1 = qnormSq W := by
    have h := qnormSq_qmul_sf W qV⁻¹.1
    rw [qnormSq_su2, mul_one] at h; exact h
  set ρ : ℝ := Real.sqrt (W1 1 ^ 2 + W1 2 ^ 2 + W1 3 ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = W1 1 ^ 2 + W1 2 ^ 2 + W1 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hex_r : ∃ r : SU2, ∀ u : SU2, qdot (r * u * r⁻¹).1 W1 = W1 0 * u.1 0 + ρ * u.1 1 := by
    by_cases h23 : W1 2 = 0 ∧ W1 3 = 0
    · by_cases h1 : 0 ≤ W1 1
      · refine ⟨1, fun u => ?_⟩
        simp only [one_mul, inv_one, mul_one]
        have hρ_eq : ρ = W1 1 := by
          dsimp only [ρ]; rw [show W1 1 ^ 2 + W1 2 ^ 2 + W1 3 ^ 2 = W1 1 ^ 2 by rw [h23.1, h23.2]; ring, Real.sqrt_sq h1]
        unfold qdot; rw [h23.1, h23.2, hρ_eq]; ring
      · push Not at h1
        let jSU : SU2 := ⟨![0, 0, 1, 0], by norm_num⟩
        refine ⟨jSU, fun u => ?_⟩
        have hρ_eq : ρ = -W1 1 := by
          dsimp only [ρ]; rw [show W1 1 ^ 2 + W1 2 ^ 2 + W1 3 ^ 2 = (-W1 1) ^ 2 by rw [h23.1, h23.2]; ring, Real.sqrt_sq (by linarith)]
        change qdot (SU2.qmul (SU2.qmul jSU.1 u.1) (SU2.qconj jSU.1)) W1 = W1 0 * u.1 0 + ρ * u.1 1
        unfold qdot SU2.qmul SU2.qconj jSU
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [h23.1, h23.2, hρ_eq]; ring
    · have ha_pos : 0 < (W1 1 + ρ) ^ 2 + W1 2 ^ 2 + W1 3 ^ 2 := by
        have h23_pos : 0 < W1 2 ^ 2 + W1 3 ^ 2 := by
          by_contra hle; push Not at hle
          have h20 : W1 2 = 0 := by nlinarith [sq_nonneg (W1 2), sq_nonneg (W1 3)]
          have h30 : W1 3 = 0 := by nlinarith [sq_nonneg (W1 2), sq_nonneg (W1 3)]
          exact h23 ⟨h20, h30⟩
        nlinarith [sq_nonneg (W1 1 + ρ)]
      set na : ℝ := Real.sqrt ((W1 1 + ρ) ^ 2 + W1 2 ^ 2 + W1 3 ^ 2)
      have hna_pos : 0 < na := Real.sqrt_pos.mpr ha_pos
      have hna_sq : na ^ 2 = 2 * ρ * (W1 1 + ρ) := by rw [Real.sq_sqrt ha_pos.le]; nlinarith [hρ_sq]
      let r : SU2 := ⟨![0, (W1 1 + ρ) / na, W1 2 / na, W1 3 / na], by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h := Real.sq_sqrt ha_pos.le; field_simp [hna_pos.ne']; linarith⟩
      refine ⟨r, fun u => ?_⟩
      change qdot (SU2.qmul (SU2.qmul r.1 u.1) (SU2.qconj r.1)) W1 = W1 0 * u.1 0 + ρ * u.1 1
      unfold qdot SU2.qmul SU2.qconj r
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hna_pos.ne']
      have hw3sq : W1 3 ^ 2 = ρ ^ 2 - W1 1 ^ 2 - W1 2 ^ 2 := by linarith [hρ_sq]
      have hw3cu : W1 3 ^ 3 = W1 3 * (ρ ^ 2 - W1 1 ^ 2 - W1 2 ^ 2) := by linear_combination W1 3 * hw3sq
      rw [hna_sq]
      ring_nf
      rw [hw3sq, hw3cu]
      ring
  obtain ⟨r, hr_dot⟩ := hex_r
  let g : SU2 → ℝ := fun u => f (r * u * r⁻¹ * qV)
  have hg_lip : IsChordalLip1 g := fun u v => by
    have h1 := hf (r * u * r⁻¹ * qV) (r * v * r⁻¹ * qV)
    rwa [su2ChordDist_mul_right_sf, su2ChordDist_mul_right_sf, su2ChordDist_mul_left_sf] at h1
  have hdot_V : ∀ u : SU2, qdot (r * u * r⁻¹ * qV).1 V = qdot u.1 (fun k => κ * e0Vec k) := fun u => by
    have h1 : qdot (r * u * r⁻¹ * qV).1 V = κ * qdot (r * u * r⁻¹ * qV).1 qV.1 := by unfold qdot; dsimp only [qV]; field_simp [hκ_pos.ne']
    have h2 : qdot (r * u * r⁻¹ * qV).1 qV.1 = (r * u * r⁻¹).1 0 := by rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]; rfl
    have h3 : (r * u * r⁻¹).1 0 = u.1 0 := SU2.normTrace_conj r u
    have h4 : qdot u.1 (fun k => κ * e0Vec k) = κ * u.1 0 := by unfold qdot e0Vec; simp; ring
    rw [h1, h2, h3, h4]
  let V0 : Fin 4 → ℝ := fun k => κ * e0Vec k
  have hZ_rot : su2Z V = su2Z V0 := by
    unfold su2Z
    rw [← integral_su2Haar_mul_right qV, ← integral_su2Haar_mul_right r⁻¹, ← integral_su2Haar_mul_left r]
    exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hdot_V u])
  have hE_rot : ∀ h : SU2 → ℝ, su2Expect V h = su2Expect V0 (fun u => h (r * u * r⁻¹ * qV)) := fun h => by
    unfold su2Expect; rw [hZ_rot, ← integral_su2Haar_mul_right qV, ← integral_su2Haar_mul_right r⁻¹, ← integral_su2Haar_mul_left r]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hdot_V u])
  set φ : ℝ := Real.arccos (W1 0 / rW)
  have hW1_0_le : -1 ≤ W1 0 / rW ∧ W1 0 / rW ≤ 1 := by
    have hsq : (W1 0) ^ 2 ≤ rW ^ 2 := by rw [hrW_sq, ← hW1_norm]; unfold qnormSq qdot; nlinarith [sq_nonneg (W1 1), sq_nonneg (W1 2), sq_nonneg (W1 3)]
    rw [le_div_iff₀ hrW_pos, div_le_iff₀ hrW_pos]; constructor <;> nlinarith
  have hcos_φ : Real.cos φ = W1 0 / rW := Real.cos_arccos hW1_0_le.1 hW1_0_le.2
  have hsin_φ : Real.sin φ = ρ / rW := by
    rw [Real.sin_arccos]
    have hid : 1 - (W1 0 / rW) ^ 2 = (ρ / rW) ^ 2 := by
      have htot : W1 0 ^ 2 + ρ ^ 2 = rW ^ 2 := by rw [hρ_sq, hrW_sq, ← hW1_norm]; unfold qnormSq qdot; ring
      field_simp [hrW_pos.ne']; linarith
    rw [hid, Real.sqrt_sq (div_nonneg hρ_nn hrW_pos.le)]
  have hW_eq_rW : ∀ u : SU2, qdot (r * u * r⁻¹ * qV).1 W = rW * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) := fun u => by
    rw [hdot_W1, hr_dot, hcos_φ, hsin_φ]; field_simp [hrW_pos.ne']
  rw [hE_rot, hE_rot f, hE_rot (fun v => qdot v.1 W)]; simp_rw [hW_eq_rW]
  have hpull_rW : su2Expect V0 (fun u => (g u - su2Expect V0 g) *
        (rW * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) -
          su2Expect V0 (fun v => rW * (v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)))) =
      rW * su2Expect V0 (fun u => (g u - su2Expect V0 g) *
        ((u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) -
          su2Expect V0 (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ))) := by
    have hE_sc : su2Expect V0 (fun v => rW * (v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)) =
        rW * su2Expect V0 (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ) := by
      unfold su2Expect; simp_rw [mul_assoc, MeasureTheory.integral_const_mul]; ring
    rw [hE_sc]
    set mg : ℝ := su2Expect V0 g
    set mw : ℝ := su2Expect V0 (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)
    unfold su2Expect
    rw [show (fun u : SU2 => (g u - mg) * (rW * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) - rW * mw) * Real.exp (qdot u.1 V0)) =
        fun u => rW * ((g u - mg) * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ - mw) * Real.exp (qdot u.1 V0)) by funext u; ring,
      MeasureTheory.integral_const_mul, mul_div_assoc]
  change |su2Expect V0 (fun u => (g u - su2Expect V0 g) *
      (rW * (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) -
        su2Expect V0 (fun v => rW * (v.1 0 * Real.cos φ + v.1 1 * Real.sin φ))))| ≤ (1 / 4 : ℝ) * rW
  rw [hpull_rW, abs_mul, abs_of_pos hrW_pos]
  suffices hcov_le : |su2Expect V0 (fun u => (g u - su2Expect V0 g) *
      ((u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) -
        su2Expect V0 (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)))| ≤ su2CPerp κ by
    have hlt := (su2CPerp_lt_quarter hκ_pos).2; nlinarith
  have hg_cont : Continuous g := continuous_of_isChordalLip1_sf hg_lip
  have hZ0_pos : 0 < su2Z V0 := by rw [su2Z_e0_eq_su2Z1 κ]; have := su2Z1_pos κ; positivity
  set wF : SU2 → ℝ := fun u => (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) -
    su2Expect V0 (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)
  have hwF_cont : Continuous wF :=
    (((continuous_su2_coord_sf 0).mul continuous_const).add ((continuous_su2_coord_sf 1).mul continuous_const)).sub continuous_const
  have hwF_bd : ∀ u : SU2, |wF u| ≤ 4 := fun u => by
    have hpt_bd : ∀ v : SU2, |v.1 0 * Real.cos φ + v.1 1 * Real.sin φ| ≤ 2 := fun v => by
      calc |v.1 0 * Real.cos φ + v.1 1 * Real.sin φ| ≤ |v.1 0 * Real.cos φ| + |v.1 1 * Real.sin φ| := abs_add_le _ _
        _ = |v.1 0| * |Real.cos φ| + |v.1 1| * |Real.sin φ| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := add_le_add
            (mul_le_mul (SU2.abs_coord_le_one v 0) (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one)
            (mul_le_mul (SU2.abs_coord_le_one v 1) (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have hEw_bd : |su2Expect V0 (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)| ≤ 2 := by
      unfold su2Expect; rw [abs_div, abs_of_pos hZ0_pos, div_le_iff₀ hZ0_pos]
      calc |∫ v : SU2, (v.1 0 * Real.cos φ + v.1 1 * Real.sin φ) * Real.exp (qdot v.1 V0) ∂su2Haar|
          ≤ ∫ v : SU2, |(v.1 0 * Real.cos φ + v.1 1 * Real.sin φ) * Real.exp (qdot v.1 V0)| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ v : SU2, (2 : ℝ) * Real.exp (qdot v.1 V0) ∂su2Haar :=
            integral_mono
              (((((continuous_su2_coord_sf 0).mul continuous_const).add ((continuous_su2_coord_sf 1).mul continuous_const)).mul
                (continuous_qdot_su2_sf V0).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_qdot_su2_sf V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun v => by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (hpt_bd v) (Real.exp_pos _).le
        _ = 2 * su2Z V0 := by unfold su2Z; rw [MeasureTheory.integral_const_mul]
    dsimp only [wF]; linarith [abs_sub (u.1 0 * Real.cos φ + u.1 1 * Real.sin φ) (su2Expect V0 (fun v => v.1 0 * Real.cos φ + v.1 1 * Real.sin φ)), hpt_bd u]
  have hstep_n : ∀ n : ℕ, |su2Expect V0 (fun u => (g u - su2Expect V0 g) * wF u)| ≤ su2CPerp κ + 32 / ((n : ℝ) + 1) := by
    intro n
    set σ : ℝ := 1 / ((n : ℝ) + 1)
    have hσ : 0 < σ := by positivity
    let Hn : SU2 → ℝ := fun u => molli4 g σ u.1
    have hHn_cont : Continuous Hn := (continuous_molli4 hg_lip σ).comp continuous_subtypeVal
    have hHn_bd := su2_cov_molli4_b4_le_cperp hκ_pos φ hg_lip hσ
    have hE_diff : |su2Expect V0 Hn - su2Expect V0 g| ≤ 4 * σ := by
      unfold su2Expect; rw [← sub_div, abs_div, abs_of_pos hZ0_pos, div_le_iff₀ hZ0_pos]
      have hia : Integrable (fun u : SU2 => Hn u * Real.exp (qdot u.1 V0)) su2Haar :=
        (hHn_cont.mul (continuous_qdot_su2_sf V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hib : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 V0)) su2Haar :=
        (hg_cont.mul (continuous_qdot_su2_sf V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hia hib,
        show (fun u : SU2 => Hn u * Real.exp (qdot u.1 V0) - g u * Real.exp (qdot u.1 V0)) =
          fun u => (Hn u - g u) * Real.exp (qdot u.1 V0) by funext u; ring]
      calc |∫ u : SU2, (Hn u - g u) * Real.exp (qdot u.1 V0) ∂su2Haar|
          ≤ ∫ u : SU2, |(Hn u - g u) * Real.exp (qdot u.1 V0)| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ u : SU2, (4 * σ) * Real.exp (qdot u.1 V0) ∂su2Haar :=
            integral_mono (((hHn_cont.sub hg_cont).mul (continuous_qdot_su2_sf V0).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_qdot_su2_sf V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun u => by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_right (molli4_approx hg_lip hσ u) (Real.exp_pos _).le
        _ = 4 * σ * su2Z V0 := by unfold su2Z; rw [MeasureTheory.integral_const_mul]
    have hcov_diff : |su2Expect V0 (fun u => (g u - su2Expect V0 g) * wF u) -
        su2Expect V0 (fun u => (Hn u - su2Expect V0 Hn) * wF u)| ≤ 32 * σ := by
      set mg : ℝ := su2Expect V0 g
      set mHn : ℝ := su2Expect V0 Hn
      unfold su2Expect; rw [← sub_div, abs_div, abs_of_pos hZ0_pos, div_le_iff₀ hZ0_pos]
      have hia : Integrable (fun u : SU2 => (g u - mg) * wF u * Real.exp (qdot u.1 V0)) su2Haar :=
        (((hg_cont.sub continuous_const).mul hwF_cont).mul (continuous_qdot_su2_sf V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hib : Integrable (fun u : SU2 => (Hn u - mHn) * wF u * Real.exp (qdot u.1 V0)) su2Haar :=
        (((hHn_cont.sub continuous_const).mul hwF_cont).mul (continuous_qdot_su2_sf V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hia hib,
        show (fun u : SU2 => (g u - mg) * wF u * Real.exp (qdot u.1 V0) -
              (Hn u - mHn) * wF u * Real.exp (qdot u.1 V0)) =
          fun u => ((g u - Hn u) + (mHn - mg)) * wF u * Real.exp (qdot u.1 V0) by funext u; ring]
      calc |∫ u : SU2, ((g u - Hn u) + (mHn - mg)) * wF u * Real.exp (qdot u.1 V0) ∂su2Haar|
          ≤ ∫ u : SU2, |((g u - Hn u) + (mHn - mg)) * wF u * Real.exp (qdot u.1 V0)| ∂su2Haar :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : SU2, (32 * σ) * Real.exp (qdot u.1 V0) ∂su2Haar :=
            integral_mono
              (((((hg_cont.sub hHn_cont).add continuous_const).mul hwF_cont).mul (continuous_qdot_su2_sf V0).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_qdot_su2_sf V0).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun u => by
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have h1 : |g u - Hn u| ≤ 4 * σ := by rw [abs_sub_comm]; exact molli4_approx hg_lip hσ u
                have h2 : |(g u - Hn u) + (mHn - mg)| ≤ 8 * σ := (abs_add_le _ _).trans (by linarith)
                calc |(g u - Hn u) + (mHn - mg)| * |wF u| ≤ (8 * σ) * 4 :=
                      mul_le_mul h2 (hwF_bd u) (abs_nonneg _) (by positivity)
                  _ = 32 * σ := by ring
        _ = 32 * σ * su2Z V0 := by unfold su2Z; rw [MeasureTheory.integral_const_mul]
    have htri := abs_sub_abs_le_abs_sub (su2Expect V0 (fun u => (g u - su2Expect V0 g) * wF u))
      (su2Expect V0 (fun u => (Hn u - su2Expect V0 Hn) * wF u))
    have h32 : 32 * σ = 32 / ((n : ℝ) + 1) := by dsimp only [σ]; ring
    linarith [hHn_bd, hcov_diff, htri, h32]
  have hlim : Tendsto (fun n : ℕ => su2CPerp κ + 32 / ((n : ℝ) + 1)) atTop (nhds (su2CPerp κ)) := by
    have hdiv : Tendsto (fun n : ℕ => (32 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (32 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
    simpa using tendsto_const_nhds.add hdiv
  exact ge_of_tendsto' hlim hstep_n

/-- **Flagship Literal `su2Haar` All-Angle Chordal `W₁ ≤ 1/4` Contraction (`su2_boltzmann_chordal_w1_quarter`)**:
For EVERY pair of staple fields `V, V' : Fin 4 → ℝ` and EVERY chordal 1-Lipschitz `f : SU2 → ℝ`
(ZERO `C¹` hypothesis, ZERO special functions, standard axioms only!):
  `|su2Expect V' f - su2Expect V f| ≤ (1 / 4) * √(qnormSq (V' - V))`! -/
theorem su2_boltzmann_chordal_w1_quarter (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V)) := by
  have hf_cont : Continuous f := continuous_of_isChordalLip1_sf hf
  set W : Fin 4 → ℝ := V' - V
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
  let Φ : ℝ → ℝ := fun t => su2Expect (Vt t) f
  have hΦ0 : Φ 0 = su2Expect V f := by
    have hVt0 : Vt 0 = V := funext fun k => by simp [Vt]
    dsimp only [Φ]; rw [hVt0]
  have hΦ1 : Φ 1 = su2Expect V' f := by
    have hVt1 : Vt 1 = V' := funext fun k => by simp [Vt, W]
    dsimp only [Φ]; rw [hVt1]
  have hdot_le : ∀ (v : Fin 4 → ℝ) (u : SU2), |qdot u.1 v| ≤ Real.sqrt (qnormSq v) := fun v u =>
    (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 v)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)))) t := by
    intro t
    have hZ_pos : 0 < su2Z (Vt t) := su2Z_pos_local (Vt t)
    set Mv : ℝ := Real.sqrt (qnormSq V); set Mw : ℝ := Real.sqrt (qnormSq W)
    have hdiff_gen : ∀ (g : SU2 → ℝ) (hg : Continuous g),
        HasDerivAt (fun s => ∫ u : SU2, g u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar)
          (∫ u : SU2, g u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      intro g hg
      obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
      let B : ℝ := |g ug| * Mw * Real.exp (Mv + (|t| + 1) * Mw)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun s u => g u * Real.exp (qdot u.1 (Vt s)))
        (F' := fun s u => g u * qdot u.1 W * Real.exp (qdot u.1 (Vt s)))
        (bound := fun _ => B) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hg.mul (continuous_qdot_su2_sf (Vt s)).rexp).aestronglyMeasurable)
        ((hg.mul (continuous_qdot_su2_sf (Vt t)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg.mul (continuous_qdot_su2_sf W)).mul (continuous_qdot_su2_sf (Vt t)).rexp).aestronglyMeasurable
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
    rw [hΦ_fun]; convert hquot using 1
    set Z := su2Z (Vt t); set mf := su2Expect (Vt t) f; set mw := su2Expect (Vt t) (fun v => qdot v.1 W)
    have h1 : ∫ u : SU2, f u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = mf * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have h2 : ∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar = mw * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hexp : ∫ u : SU2, (f u - mf) * (qdot u.1 W - mw) * Real.exp (qdot u.1 (Vt t)) ∂su2Haar =
        (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mf * mw * Z := by
      have hpt : (fun u : SU2 => (f u - mf) * (qdot u.1 W - mw) * Real.exp (qdot u.1 (Vt t))) =
          fun u => ((f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) - mw * (f u * Real.exp (qdot u.1 (Vt t)))) -
            mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) + (mf * mw) * Real.exp (qdot u.1 (Vt t)) := by funext u; ring
      have hi1 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        ((hf_cont.mul (continuous_qdot_su2_sf W)).mul (continuous_qdot_su2_sf (Vt t)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mw * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul (hf_cont.mul (continuous_qdot_su2_sf (Vt t)).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul ((continuous_qdot_su2_sf W).mul (continuous_qdot_su2_sf (Vt t)).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mf * mw) * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2_sf (Vt t)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mw * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mw * (f u * Real.exp (qdot u.1 (Vt t))) -
          mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi12.sub hi3
      rw [hpt, integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1, h2]
      change (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mw * (mf * Z) - mf * (mw * Z) + mf * mw * Z = _
      ring
    unfold su2Expect; rw [hexp, h1, h2]
    change ((∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) - mf * mw * Z) / Z =
      ((∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) * Z - mf * Z * (mw * Z)) / Z ^ 2
    field_simp [hZ_pos.ne']
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun v => qdot v.1 W)))‖ ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq W) := fun t _ => by
    simpa [Real.norm_eq_abs] using su2_boltzmann_chordal_cov_le_quarter (Vt t) W hf
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hΦ_deriv t).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hΦ1, hΦ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Scaled literal `su2Haar` chordal `W₁ ≤ 1/4` contraction for `c`-Lipschitz functions. -/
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

end LiteralSU2ChordalW1Quarter

/-! ## Section 1B: Literal Finite-Volume 4D `SU(2)` `GlauberW1System` Instantiation (`ρ = 3`, `C = β / 4`) -/

section LiteralGlauberW1System

private lemma continuous_finset_sum_dp {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert x s hx ih =>
    have hpt : (fun a => ∑ i ∈ insert x s, f i a) = fun a => f x a + ∑ i ∈ s, f i a :=
      funext fun a => Finset.sum_insert hx
    rw [hpt]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_sf {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hpt : (fun a => ∑ i ∈ insert x s, f i a) = fun a => f x a + ∑ i ∈ s, f i a :=
      funext fun a => Finset.sum_insert hx
    rw [hpt]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_dp {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hpt : (fun a => ∑ i ∈ insert x s, f i a) = fun a => f x a + ∑ i ∈ s, f i a :=
      funext fun a => Finset.sum_insert hx
    rw [hpt, Finset.sum_insert hx]
    have hsum_int : Integrable (fun a => ∑ i ∈ s, f i a) μ :=
      integrable_finset_sum_sf s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma int_add_sf {f g : SU2 → ℝ} (hf : Integrable f su2Haar) (hg : Integrable g su2Haar) :
    (∫ u, f u + g u ∂su2Haar) = (∫ u, f u ∂su2Haar) + (∫ u, g u ∂su2Haar) :=
  MeasureTheory.integral_add hf hg

private lemma int_sub_sf {f g : SU2 → ℝ} (hf : Integrable f su2Haar) (hg : Integrable g su2Haar) :
    (∫ u, f u - g u ∂su2Haar) = (∫ u, f u ∂su2Haar) - (∫ u, g u ∂su2Haar) :=
  MeasureTheory.integral_sub hf hg

private lemma intI_add_sf {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + (∫ x in a..b, g x) :=
  intervalIntegral.integral_add hf hg

private lemma intI_sub_sf {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, f x - g x) = (∫ x in a..b, f x) - (∫ x in a..b, g x) :=
  intervalIntegral.integral_sub hf hg

private lemma su2TiltedZ_pos {Φ : SU2 → ℝ} (hΦ : Continuous Φ) : 0 < su2TiltedZ Φ := by
  unfold su2TiltedZ
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hΦ.continuousOn
  have hle : Real.exp (Φ u0) ≤ ∫ u : SU2, Real.exp (Φ u) ∂su2Haar := by
    calc Real.exp (Φ u0) = ∫ _ : SU2, Real.exp (Φ u0) ∂su2Haar := by simp
      _ ≤ ∫ u : SU2, Real.exp (Φ u) ∂su2Haar :=
          integral_mono (integrable_const _)
            (hΦ.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun u => Real.exp_le_exp.mpr (hu0 (Set.mem_univ u))
  exact (Real.exp_pos _).trans_le hle

private lemma continuous_su2Z_of_continuous' {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {V : α → Fin 4 → ℝ} (hV : ∀ k : Fin 4, Continuous (fun a => V a k)) :
    Continuous (fun a => su2Z (V a)) := by
  rw [continuous_iff_continuousAt]; intro a0
  have hcont_n : Continuous (fun a => Real.sqrt (qnormSq (V a))) := by
    refine Real.continuous_sqrt.comp ?_
    unfold qnormSq qdot
    exact ((((hV 0).mul (hV 0)).add ((hV 1).mul (hV 1))).add ((hV 2).mul (hV 2))).add ((hV 3).mul (hV 3))
  have hnbhd : {a : α | Real.sqrt (qnormSq (V a)) < Real.sqrt (qnormSq (V a0)) + 1} ∈ 𝓝 a0 :=
    (isOpen_lt hcont_n continuous_const).mem_nhds (show Real.sqrt (qnormSq (V a0)) < Real.sqrt (qnormSq (V a0)) + 1 by linarith)
  refine continuousAt_of_dominated (μ := su2Haar)
    (bound := fun _ => Real.exp (Real.sqrt (qnormSq (V a0)) + 1)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun a => (continuous_qdot_su2_sf (V a)).rexp.aestronglyMeasurable
  · filter_upwards [hnbhd] with a ha
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hdot : qdot u.1 (V a) ≤ Real.sqrt (qnormSq (V a)) := (le_abs_self _).trans
      ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _)).mpr
        (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 (V a)))
    exact Real.exp_le_exp.mpr (hdot.trans ha.le)
  · refine Eventually.of_forall fun u => Continuous.continuousAt (Continuous.rexp ?_)
    unfold qdot
    exact ((((continuous_const.mul (hV 0)).add (continuous_const.mul (hV 1))).add
      (continuous_const.mul (hV 2))).add (continuous_const.mul (hV 3)))

private lemma continuous_singleLinkCond_gen {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  unfold singleLinkCond singleLinkZ
  have hupd : Continuous (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) :=
    continuous_pi fun x => by
      by_cases hx : x = e
      · subst hx; simpa using continuous_snd
      · simp only [Function.update_of_ne hx]; exact (continuous_apply x).comp continuous_fst
  have hden : Continuous (fun U : E → SU2 => ∫ u : SU2, Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    have hcomp : Continuous (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) :=
      (hS.comp hupd).rexp
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcomp.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hcomp.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hcomp.comp (continuous_id.prodMk (continuous_const (y := u))))
  have hnum : Continuous (fun U : E → SU2 => ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    have hcomp : Continuous (fun p : (E → SU2) × SU2 => F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
      (hF.comp hupd).mul (hS.comp hupd).rexp
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcomp.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hcomp.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hcomp.comp (continuous_id.prodMk (continuous_const (y := u))))
  have hden_ne : ∀ U : E → SU2, (∫ u : SU2, Real.exp (S (Function.update U e u)) ∂su2Haar) ≠ 0 := fun U => by
    have hS_u : Continuous (fun u : SU2 => S (Function.update U e u)) :=
      hS.comp (hupd.comp ((continuous_const (y := U)).prodMk continuous_id))
    exact (su2TiltedZ_pos hS_u).ne'
  exact (hden.inv₀ hden_ne).mul hnum

private lemma isOpenPosMeasure_piHaar {E : Type*} [Fintype E] :
    (piHaar E).IsOpenPosMeasure := by
  classical
  constructor
  intro U hU hne
  obtain ⟨f, hf⟩ := hne
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hU f hf
  have hpi_sub : Set.univ.pi (fun i : E => if i ∈ I then t i else Set.univ) ⊆ U := by
    intro g hg
    apply hsub
    intro i hi
    have hgi := hg i (Set.mem_univ i)
    simp only [hi, ↓reduceIte] at hgi
    exact hgi
  have hpos_i : ∀ i : E, su2Haar (if i ∈ I then t i else Set.univ) ≠ 0 := fun i => by
    split_ifs with hi
    · exact (ht i hi).1.measure_ne_zero su2Haar ⟨f i, (ht i hi).2⟩
    · simp
  have hpi_pos : piHaar E (Set.univ.pi (fun i : E => if i ∈ I then t i else Set.univ)) ≠ 0 := by
    unfold piHaar
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hpos_i i
  exact fun h0 => hpi_pos (le_antisymm ((measure_mono hpi_sub).trans h0.le) bot_le)

private lemma su2ChordDist_eq_zero_iff (u w : SU2) : su2ChordDist u w = 0 ↔ u = w := by
  constructor
  · intro h
    unfold su2ChordDist su2ChordSq at h
    have h0 : qnormSq (u.1 - w.1) = 0 :=
      (Real.sqrt_eq_zero (qnormSq_nonneg (u.1 - w.1))).mp h
    apply Subtype.ext; funext k
    unfold qnormSq qdot at h0; simp only [Pi.sub_apply, ← sq] at h0
    have hsq : (u.1 k - w.1 k) ^ 2 = 0 := by
      fin_cases k
      · change (u.1 0 - w.1 0) ^ 2 = 0
        nlinarith [sq_nonneg (u.1 0 - w.1 0), sq_nonneg (u.1 1 - w.1 1),
          sq_nonneg (u.1 2 - w.1 2), sq_nonneg (u.1 3 - w.1 3)]
      · change (u.1 1 - w.1 1) ^ 2 = 0
        nlinarith [sq_nonneg (u.1 0 - w.1 0), sq_nonneg (u.1 1 - w.1 1),
          sq_nonneg (u.1 2 - w.1 2), sq_nonneg (u.1 3 - w.1 3)]
      · change (u.1 2 - w.1 2) ^ 2 = 0
        nlinarith [sq_nonneg (u.1 0 - w.1 0), sq_nonneg (u.1 1 - w.1 1),
          sq_nonneg (u.1 2 - w.1 2), sq_nonneg (u.1 3 - w.1 3)]
      · change (u.1 3 - w.1 3) ^ 2 = 0
        nlinarith [sq_nonneg (u.1 0 - w.1 0), sq_nonneg (u.1 1 - w.1 1),
          sq_nonneg (u.1 2 - w.1 2), sq_nonneg (u.1 3 - w.1 3)]
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl; unfold su2ChordDist su2ChordSq qnormSq qdot; simp

private lemma su2ChordDist_le_two (u w : SU2) : su2ChordDist u w ≤ 2 := by
  unfold su2ChordDist su2ChordSq; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
  have hcs := qdot_sq_le u.1 w.1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
  have hexp : qnormSq (u.1 - w.1) = qnormSq u.1 + qnormSq w.1 - 2 * qdot u.1 w.1 := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
  rw [hexp, qnormSq_su2, qnormSq_su2]; nlinarith

private lemma continuous_su2ChordDist_right (u : SU2) : Continuous (fun w : SU2 => su2ChordDist u w) := by
  unfold su2ChordDist su2ChordSq qnormSq qdot
  refine Real.continuous_sqrt.comp ?_
  have hc : ∀ k : Fin 4, Continuous (fun w : SU2 => (u.1 k - w.1 k) * (u.1 k - w.1 k)) := fun k =>
    (continuous_const.sub (continuous_su2_coord_sf k)).mul (continuous_const.sub (continuous_su2_coord_sf k))
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

private lemma isChordalLinkLip_abs_sub_le {L T : ℕ} [NeZero L] [NeZero T]
    {F : Config4 L T → ℝ} {v : Link4 L T → ℝ} (hF : IsChordalLinkLip F v)
    (U V : Config4 L T) :
    |F U - F V| ≤ ∑ e : Link4 L T, v e * su2ChordDist (U e) (V e) := by
  classical
  have hgen : ∀ (s : Finset (Link4 L T)) (U' V' : Config4 L T),
      (∀ e, e ∉ s → U' e = V' e) →
      |F U' - F V'| ≤ ∑ e ∈ s, v e * su2ChordDist (U' e) (V' e) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro U' V' h
      have heq : U' = V' := funext fun e => h e (Finset.notMem_empty e)
      simp [heq]
    | insert a s ha ih =>
      intro U' V' h
      let W : Config4 L T := Function.update U' a (V' a)
      have h1 : |F U' - F W| ≤ v a * su2ChordDist (U' a) (V' a) := by
        have hstep := hF.2 U' W a fun l hl => by simp [W, hl]
        simpa [W] using hstep
      have h2 : |F W - F V'| ≤ ∑ e ∈ s, v e * su2ChordDist (U' e) (V' e) := by
        have hW : ∀ e, e ∉ s → W e = V' e := fun e he => by
          by_cases hea : e = a
          · subst hea; simp [W]
          · simp [W, hea]; exact h e (by simp [hea, he])
        have hih := ih W V' hW
        have hcongr : ∑ e ∈ s, v e * su2ChordDist (W e) (V' e) =
            ∑ e ∈ s, v e * su2ChordDist (U' e) (V' e) :=
          Finset.sum_congr rfl fun e he => by
            have hea : e ≠ a := fun h' => ha (h' ▸ he)
            simp [W, hea]
        rwa [hcongr] at hih
      rw [Finset.sum_insert ha]
      calc |F U' - F V'| = |(F U' - F W) + (F W - F V')| := by ring_nf
        _ ≤ |F U' - F W| + |F W - F V'| := abs_add_le _ _
        _ ≤ v a * su2ChordDist (U' a) (V' a) + ∑ e ∈ s, v e * su2ChordDist (U' e) (V' e) :=
            add_le_add h1 h2
  exact hgen Finset.univ U V (fun _ h => absurd (Finset.mem_univ _) h)

private lemma continuous_of_isChordalLinkLip {L T : ℕ} [NeZero L] [NeZero T]
    {F : Config4 L T → ℝ} {v : Link4 L T → ℝ} (hF : IsChordalLinkLip F v) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff]
  intro ε hε
  let g : Config4 L T → ℝ := fun V => ∑ e : Link4 L T, v e * su2ChordDist (U e) (V e)
  have hg_cont : Continuous g :=
    continuous_finset_sum_dp _ fun e _ =>
      continuous_const.mul ((continuous_su2ChordDist_right (U e)).comp (continuous_apply e))
  have hgU : g U = 0 := Finset.sum_eq_zero fun e _ => by
    rw [(su2ChordDist_eq_zero_iff _ _).mpr rfl, mul_zero]
  have hnhds : {V : Config4 L T | g V < ε} ∈ 𝓝 U :=
    (isOpen_lt hg_cont continuous_const).mem_nhds (by simpa [hgU] using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun V hV => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (isChordalLinkLip_abs_sub_le hF U V).trans_lt (hball hV)

private lemma wilson4DMatrix_quarter_eq_stapleMult4 {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e e' : Link4 L T) :
    wilson4DMatrix (su2ChordalCoeff β / 4) e e' = (β / 4) * (stapleMult4 e e' : ℝ) := by
  unfold wilson4DMatrix stapleMult4 su2ChordalCoeff
  by_cases hee' : e' = e
  · simp [hee']
  · simp only [hee', ↓reduceIte]
    have hcoeff : 4 * (β / 4 / 4) = β / 4 := by ring
    simp_rw [hcoeff]
    have hdisj : Set.PairwiseDisjoint
        (Finset.univ.filter fun γ : Fin 4 => γ ≠ e.2 : Set (Fin 4))
        (fun γ =>
          let p : Fin 4 × Fin 4 := if e.2 < γ then (e.2, γ) else (γ, e.2)
          ({(e.1, p), (backSite4 e.1 γ, p)} : Finset (Site4 L T × (Fin 4 × Fin 4)))) := by
      intro γ₁ h₁ γ₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro qp hq₁ hq₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
      have hp_eq : (if e.2 < γ₁ then (e.2, γ₁) else (γ₁, e.2)) =
          (if e.2 < γ₂ then (e.2, γ₂) else (γ₂, e.2)) := by
        rcases hq₁ with rfl | rfl <;> rcases hq₂ with h | h <;> exact congrArg Prod.snd h
      have h1ne : γ₁ ≠ e.2 := (Finset.mem_filter.mp h₁).2
      have h2ne : γ₂ ≠ e.2 := (Finset.mem_filter.mp h₂).2
      split_ifs at hp_eq with c1 c2
      · exact hne (congrArg Prod.snd hp_eq)
      · exact h2ne (congrArg Prod.fst hp_eq).symm
      · exact h1ne (congrArg Prod.fst hp_eq)
      · exact hne (congrArg Prod.fst hp_eq)
    have hback_ne : ∀ γ : Fin 4, backSite4 e.1 γ ≠ e.1 := fun γ h => by
      have hstep : stepSite4 e.1 γ = e.1 := by
        conv_lhs => rw [← h]
        exact stepSite4_backSite4 e.1 γ
      have hfin : ∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ a : Fin n, finSuccMod a ≠ a := by
        intro n _ hn a ha
        have hval := congrArg Fin.val ha
        simp only [finSuccMod] at hval
        by_cases hlt : a.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have : a.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hval; omega
      fin_cases γ
      · exact hfin hL e.1.1 (congrArg Prod.fst hstep)
      · exact hfin hL e.1.2.1 (congrArg (fun s => s.2.1) hstep)
      · exact hfin hL e.1.2.2.1 (congrArg (fun s => s.2.2.1) hstep)
      · exact hfin hT e.1.2.2.2 (congrArg (fun s => s.2.2.2) hstep)
    unfold incidentPlaqs4
    rw [Finset.sum_biUnion hdisj]
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hγne : γ ≠ e.2 := (Finset.mem_filter.mp hγ).2
    have hpair_ne : (e.1, if e.2 < γ then (e.2, γ) else (γ, e.2)) ≠
        (backSite4 e.1 γ, if e.2 < γ then (e.2, γ) else (γ, e.2)) :=
      fun h => hback_ne γ (congrArg Prod.fst h).symm
    rw [Finset.sum_pair hpair_ne]
    have hplaq_symm : ∀ (x : Site4 L T) (μ ν : Fin 4), plaqLinks4 x μ ν = plaqLinks4 x ν μ := fun x μ ν => by
      ext l; simp only [plaqLinks4, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hfwd_iff : e' ∈ plaqLinks4 e.1 (if e.2 < γ then e.2 else γ) (if e.2 < γ then γ else e.2) ↔
        e' ∈ fwdStapleLinks4 e γ := by
      have hp : plaqLinks4 e.1 (if e.2 < γ then e.2 else γ) (if e.2 < γ then γ else e.2) =
          plaqLinks4 e.1 e.2 γ := by
        split_ifs
        · rfl
        · exact hplaq_symm e.1 γ e.2
      rw [hp]; unfold plaqLinks4 fwdStapleLinks4
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact absurd h hee'
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
    have hbwd_iff : e' ∈ plaqLinks4 (backSite4 e.1 γ) (if e.2 < γ then e.2 else γ) (if e.2 < γ then γ else e.2) ↔
        e' ∈ bwdStapleLinks4 e γ := by
      have hp : plaqLinks4 (backSite4 e.1 γ) (if e.2 < γ then e.2 else γ) (if e.2 < γ then γ else e.2) =
          plaqLinks4 (backSite4 e.1 γ) e.2 γ := by
        split_ifs
        · rfl
        · exact hplaq_symm _ γ e.2
      rw [hp]; unfold plaqLinks4 bwdStapleLinks4
      rw [stepSite4_backSite4 e.1 γ]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h hee'
        · exact Or.inl h
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have hif1 : (if e' ∈ plaqLinks4 e.1 (if e.2 < γ then (e.2, γ) else (γ, e.2)).1
          (if e.2 < γ then (e.2, γ) else (γ, e.2)).2 then β / 4 else 0) =
        (β / 4) * ((if e' ∈ fwdStapleLinks4 e γ then (1 : ℕ) else 0) : ℝ) := by
      have h1 : (if e.2 < γ then (e.2, γ) else (γ, e.2)).1 = if e.2 < γ then e.2 else γ := by split_ifs <;> rfl
      have h2 : (if e.2 < γ then (e.2, γ) else (γ, e.2)).2 = if e.2 < γ then γ else e.2 := by split_ifs <;> rfl
      simp only [h1, h2, hfwd_iff]; split_ifs <;> simp
    have hif2 : (if e' ∈ plaqLinks4 (backSite4 e.1 γ) (if e.2 < γ then (e.2, γ) else (γ, e.2)).1
          (if e.2 < γ then (e.2, γ) else (γ, e.2)).2 then β / 4 else 0) =
        (β / 4) * ((if e' ∈ bwdStapleLinks4 e γ then (1 : ℕ) else 0) : ℝ) := by
      have h1 : (if e.2 < γ then (e.2, γ) else (γ, e.2)).1 = if e.2 < γ then e.2 else γ := by split_ifs <;> rfl
      have h2 : (if e.2 < γ then (e.2, γ) else (γ, e.2)).2 = if e.2 < γ then γ else e.2 := by split_ifs <;> rfl
      simp only [h1, h2, hbwd_iff]; split_ifs <;> simp
    rw [hif1, hif2, Nat.cast_add, mul_add]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Single-link conditional expectation chordal-Lipschitz update using our literal `su2Haar` `W₁ ≤ 1/4`
contraction (`su2_boltzmann_chordal_w1_quarter_scaled`)! -/
theorem isChordalLinkLip_singleLinkCond_quarter {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L T → ℝ} {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (e : Link4 L T) :
    IsChordalLinkLip (singleLinkCond (wilsonAction4 β) e F)
      (dobrushinUpdate (wilson4DMatrix (su2ChordalCoeff β / 4)) e v) := by
  have hF_cont : Continuous F := continuous_of_isChordalLinkLip hF_lip
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold dobrushinUpdate
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e')
        (mul_nonneg (wilson4DMatrix_nonneg (by unfold su2ChordalCoeff; positivity) e e') (hF_lip.1 e))
  · unfold dobrushinUpdate
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x; by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F U,
          singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F V]
      set VU : Fin 4 → ℝ := fun k => β * stapleSum4 U e k
      set VV : Fin 4 → ℝ := fun k => β * stapleSum4 V e k
      set fU : SU2 → ℝ := fun u => F (Function.update U e u)
      set fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hZpos : 0 < su2Z VU := su2Z_pos_local VU
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e' * su2ChordDist (U e') (V e') := by
        unfold su2Expect
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfU_cont.mul (continuous_qdot_su2_sf VU).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfV_cont.mul (continuous_qdot_su2_sf VU).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos,
          ← integral_sub hiU hiV,
          show (fun u : SU2 => fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) =
            fun u => (fU u - fV u) * Real.exp (qdot u.1 VU) by funext u; ring]
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (qdot u.1 VU) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (qdot u.1 VU)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v e' * su2ChordDist (U e') (V e')) * Real.exp (qdot u.1 VU) ∂su2Haar :=
              integral_mono
                (((hfU_cont.sub hfV_cont).mul (continuous_qdot_su2_sf VU).rexp).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul (continuous_qdot_su2_sf VU).rexp).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun u => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  have := hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => by
                    by_cases hxe : x = e
                    · subst hxe; simp
                    · simp [Function.update, hxe, hUV x hx]
                  simpa [Function.update, he'] using this
          _ = v e' * su2ChordDist (U e') (V e') * su2Z VU := by unfold su2Z; rw [MeasureTheory.integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v e * su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update V e u) (Function.update V e w) e fun x hx => by simp [Function.update, hx]
        simpa [Function.update] using this
      have hw1 := su2_boltzmann_chordal_w1_quarter_scaled VV VU (hF_lip.1 e) hfV_lip
      have hVdiff : Real.sqrt (qnormSq (VU - VV)) ≤ β * (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e') := by
        have hsq : qnormSq (VU - VV) = β ^ 2 * qnormSq (stapleSum4 U e - stapleSum4 V e) := by
          unfold VU VV qnormSq qdot; simp only [Pi.sub_apply]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        have hst := ((stapleSum4_diff_norm_le hL hT e).2.2 e' he' U V hUV).1
        linarith [mul_le_mul_of_nonneg_left hst hβ]
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          wilson4DMatrix (su2ChordalCoeff β / 4) e e' * v e * su2ChordDist (U e') (V e') := by
        rw [wilson4DMatrix_quarter_eq_stapleMult4 hL hT β e e']
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (1 / 4 : ℝ) * v e * Real.sqrt (qnormSq (VU - VV)) := hw1
          _ ≤ (1 / 4 : ℝ) * v e * (β * (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left hVdiff (mul_nonneg (by norm_num) (hF_lip.1 e))
          _ = (β / 4) * (stapleMult4 e e' : ℝ) * v e * su2ChordDist (U e') (V e') := by ring
      calc |su2Expect VU fU - su2Expect VV fV|
          = |(su2Expect VU fU - su2Expect VU fV) + (su2Expect VU fV - su2Expect VV fV)| := by ring_nf
        _ ≤ |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := abs_add_le _ _
        _ ≤ v e' * su2ChordDist (U e') (V e') +
              wilson4DMatrix (su2ChordalCoeff β / 4) e e' * v e * su2ChordDist (U e') (V e') :=
            add_le_add hterm1 hterm2
        _ = (v e' + wilson4DMatrix (su2ChordalCoeff β / 4) e e' * v e) * su2ChordDist (U e') (V e') := by ring

/-- Concrete finite-volume algebra of chordal-Lipschitz observables on `Config4 L T` equipped with
the literal 4D `SU(2)` Wilson Gibbs inner product at coupling `β`. -/
@[ext]
structure LipConfig4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) where
  toFun : Config4 L T → ℝ
  isLip : ∃ v : Link4 L T → ℝ, IsChordalLinkLip toFun v

namespace LipConfig4

variable {L T : ℕ} [NeZero L] [NeZero T] {β : ℝ}

lemma continuous (F : LipConfig4 L T β) : Continuous F.toFun :=
  let ⟨_, hv⟩ := F.isLip; continuous_of_isChordalLinkLip hv

lemma bounded (F : LipConfig4 L T β) : ∃ M : ℝ, ∀ U, |F.toFun U| ≤ M := by
  obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.abs.continuousOn
  exact ⟨|F.toFun U0|, fun U => hU0 (Set.mem_univ U)⟩

instance : Zero (LipConfig4 L T β) :=
  ⟨⟨fun _ => 0, ⟨fun _ => 0, fun _ => le_rfl, fun _ _ _ _ => by simp⟩⟩⟩

instance : Add (LipConfig4 L T β) :=
  ⟨fun F G => ⟨fun U => F.toFun U + G.toFun U, by
    rcases F.isLip with ⟨vF, hF⟩; rcases G.isLip with ⟨vG, hG⟩
    refine ⟨fun e => vF e + vG e, fun e => add_nonneg (hF.1 e) (hG.1 e), fun U V e hUV => ?_⟩
    calc |(F.toFun U + G.toFun U) - (F.toFun V + G.toFun V)|
        = |(F.toFun U - F.toFun V) + (G.toFun U - G.toFun V)| := by ring_nf
      _ ≤ |F.toFun U - F.toFun V| + |G.toFun U - G.toFun V| := abs_add_le _ _
      _ ≤ vF e * su2ChordDist (U e) (V e) + vG e * su2ChordDist (U e) (V e) :=
          add_le_add (hF.2 U V e hUV) (hG.2 U V e hUV)
      _ = (vF e + vG e) * su2ChordDist (U e) (V e) := by ring⟩⟩

instance : Neg (LipConfig4 L T β) :=
  ⟨fun F => ⟨fun U => -F.toFun U, by
    rcases F.isLip with ⟨vF, hF⟩
    refine ⟨vF, hF.1, fun U V e hUV => ?_⟩
    rw [show -F.toFun U - -F.toFun V = -(F.toFun U - F.toFun V) by ring, abs_neg]
    exact hF.2 U V e hUV⟩⟩

instance : Sub (LipConfig4 L T β) :=
  ⟨fun F G => ⟨fun U => F.toFun U - G.toFun U, by
    rcases F.isLip with ⟨vF, hF⟩; rcases G.isLip with ⟨vG, hG⟩
    refine ⟨fun e => vF e + vG e, fun e => add_nonneg (hF.1 e) (hG.1 e), fun U V e hUV => ?_⟩
    calc |(F.toFun U - G.toFun U) - (F.toFun V - G.toFun V)|
        = |(F.toFun U - F.toFun V) + (G.toFun V - G.toFun U)| := by ring_nf
      _ ≤ |F.toFun U - F.toFun V| + |G.toFun V - G.toFun U| := abs_add_le _ _
      _ ≤ vF e * su2ChordDist (U e) (V e) + vG e * su2ChordDist (U e) (V e) := by
          rw [abs_sub_comm (G.toFun V)]; exact add_le_add (hF.2 U V e hUV) (hG.2 U V e hUV)
      _ = (vF e + vG e) * su2ChordDist (U e) (V e) := by ring⟩⟩

instance : SMul ℝ (LipConfig4 L T β) :=
  ⟨fun a F => ⟨fun U => a * F.toFun U, by
    rcases F.isLip with ⟨vF, hF⟩
    refine ⟨fun e => |a| * vF e, fun e => mul_nonneg (abs_nonneg a) (hF.1 e), fun U V e hUV => ?_⟩
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.2 U V e hUV) (abs_nonneg a)⟩⟩

instance : AddCommGroup (LipConfig4 L T β) where
  add_assoc F G H := by ext U; exact add_assoc _ _ _
  zero_add F := by ext U; exact zero_add _
  add_zero F := by ext U; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel F := by ext U; exact neg_add_cancel _
  sub_eq_add_neg F G := by ext U; exact sub_eq_add_neg _ _
  add_comm F G := by ext U; exact add_comm _ _

instance : Module ℝ (LipConfig4 L T β) where
  one_smul F := by ext U; exact one_mul _
  mul_smul a b F := by ext U; exact mul_assoc a b _
  smul_zero a := by ext U; exact mul_zero a
  smul_add a F G := by ext U; exact mul_add a _ _
  add_smul a b F := by ext U; exact add_mul a b _
  zero_smul F := by ext U; exact zero_mul _

private lemma continuous_wilsonAction4 (β : ℝ) : Continuous (wilsonAction4 (L := L) (T := T) β) := by
  unfold wilsonAction4
  refine continuous_const.mul (continuous_finset_sum_dp _ fun x _ => continuous_finset_sum_dp _ fun p _ => ?_)
  unfold plaquetteHol4
  have hc : ∀ l : Link4 L T, Continuous (fun U : Config4 L T => U l) := fun l => continuous_apply l
  exact SU2.continuous_normTrace.comp ((((hc _).mul (hc _)).mul (continuous_inv.comp (hc _))).mul
    (continuous_inv.comp (hc _)))

private lemma bounded_wilsonAction4 (β : ℝ) : ∃ B : ℝ, ∀ U : Config4 L T, |wilsonAction4 β U| ≤ B := by
  obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_wilsonAction4 (L := L) (T := T) β).abs.continuousOn
  exact ⟨|wilsonAction4 β U0|, fun U => hU0 (Set.mem_univ U)⟩

private lemma mul_bounded (F G : LipConfig4 L T β) : ∃ M : ℝ, ∀ U, |F.toFun U * G.toFun U| ≤ M := by
  obtain ⟨MF, hMF⟩ := F.bounded; obtain ⟨MG, hMG⟩ := G.bounded
  refine ⟨MF * MG, fun U => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hMF U) (hMG U) (abs_nonneg _) ((abs_nonneg _).trans (hMF U))

/-- Literal 4D Wilson Gibbs inner product `⟪F, G⟫ = wilsonExpect4 L T β (F * G)` on `LipConfig4 L T β`. -/
def wilsonInner (F G : LipConfig4 L T β) : ℝ :=
  wilsonExpect4 L T β (fun U => F.toFun U * G.toFun U)

@[instance_reducible]
def core (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) : InnerProductSpace.Core ℝ (LipConfig4 L T β) where
  inner := wilsonInner
  conj_inner_symm F G := by
    simp only [RCLike.conj_to_real, wilsonInner, mul_comm]
  re_inner_nonneg F := by
    simp only [RCLike.re_to_real, wilsonInner, wilsonExpect4_eq_gibbsExpect]
    unfold gibbsExpect
    refine mul_nonneg (inv_nonneg.mpr (gibbsPartition_pos (continuous_wilsonAction4 β).measurable
      (bounded_wilsonAction4 β)).le) ?_
    exact integral_nonneg fun U => mul_nonneg (mul_self_nonneg (F.toFun U)) (Real.exp_pos _).le
  add_left F G H := by
    simp only [wilsonInner, wilsonExpect4_eq_gibbsExpect]
    have hpt : (fun U => (F + G).toFun U * H.toFun U) =
        fun U => F.toFun U * H.toFun U + G.toFun U * H.toFun U := funext fun U => add_mul _ _ _
    rw [hpt]
    exact gibbsExpect_add (continuous_wilsonAction4 β).measurable (bounded_wilsonAction4 β)
      (F.continuous.mul H.continuous).measurable (mul_bounded F H)
      (G.continuous.mul H.continuous).measurable (mul_bounded G H)
  smul_left F G c := by
    simp only [RCLike.conj_to_real, wilsonInner, wilsonExpect4_eq_gibbsExpect]
    have hpt : (fun U => (c • F).toFun U * G.toFun U) = fun U => c * (F.toFun U * G.toFun U) :=
      funext fun U => mul_assoc c _ _
    rw [hpt]
    exact gibbsExpect_const_mul c
  definite F hF := by
    simp only [wilsonInner, wilsonExpect4_eq_gibbsExpect] at hF
    unfold gibbsExpect at hF
    have hZ : 0 < gibbsPartition (wilsonAction4 (L := L) (T := T) β) :=
      gibbsPartition_pos (continuous_wilsonAction4 β).measurable (bounded_wilsonAction4 β)
    have hint0 : ∫ U : Config4 L T, F.toFun U * F.toFun U * gibbsWeight (wilsonAction4 β) U ∂piHaar (Link4 L T) = 0 :=
      (mul_eq_zero.mp hF).resolve_left (inv_ne_zero hZ.ne')
    have hcont : Continuous (fun U : Config4 L T => F.toFun U * F.toFun U * gibbsWeight (wilsonAction4 β) U) :=
      (F.continuous.mul F.continuous).mul (continuous_wilsonAction4 β).rexp
    have hnn : ∀ U : Config4 L T, 0 ≤ F.toFun U * F.toFun U * gibbsWeight (wilsonAction4 β) U := fun U =>
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
    have : (piHaar (Link4 L T)).IsOpenPosMeasure := isOpenPosMeasure_piHaar
    have hzero := (integral_eq_zero_iff_of_nonneg hnn
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint0
    have hpt : ∀ U : Config4 L T, F.toFun U * F.toFun U * gibbsWeight (wilsonAction4 β) U = 0 :=
      fun U => congrFun (hcont.ae_eq_iff_eq (piHaar (Link4 L T)) continuous_const |>.mp hzero) U
    ext U
    have hU := hpt U
    have hexp : gibbsWeight (wilsonAction4 β) U ≠ 0 := (Real.exp_pos _).ne'
    have hsq : F.toFun U * F.toFun U = 0 := (mul_eq_zero.mp hU).resolve_right hexp
    exact mul_self_eq_zero.mp hsq

instance instNormedAddCommGroup : NormedAddCommGroup (LipConfig4 L T β) :=
  (core L T β).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (LipConfig4 L T β) :=
  InnerProductSpace.ofCore (core L T β).toCore

lemma inner_eq (F G : LipConfig4 L T β) :
    ⟪F, G⟫ = wilsonExpect4 L T β (fun U => F.toFun U * G.toFun U) := rfl

lemma norm_sq_eq (F : LipConfig4 L T β) :
    ‖F‖ ^ 2 = wilsonExpect4 L T β (fun U => (F.toFun U) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  congr 1; funext U; ring

/-- Constant vacuum observable `1 ∈ LipConfig4 L T β`. -/
def vac : LipConfig4 L T β :=
  ⟨fun _ => 1, ⟨fun _ => 0, fun _ => le_rfl, fun _ _ _ _ => by simp⟩⟩

/-- Exact linkwise chordal Lipschitz seminorm `lip e F` on `LipConfig4 L T β`. -/
def chordalLip (e : Link4 L T) (F : LipConfig4 L T β) : ℝ :=
  sInf { c : ℝ | 0 ≤ c ∧ ∀ (U : Config4 L T) (u w : SU2),
    |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤ c * su2ChordDist u w }

lemma chordalLip_nonempty (e : Link4 L T) (F : LipConfig4 L T β) :
    { c : ℝ | 0 ≤ c ∧ ∀ (U : Config4 L T) (u w : SU2),
      |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤ c * su2ChordDist u w }.Nonempty := by
  rcases F.isLip with ⟨v, hv⟩
  refine ⟨v e, hv.1 e, fun U u w => ?_⟩
  have h := hv.2 (Function.update U e u) (Function.update U e w) e fun l hl => by simp [Function.update, hl]
  simpa [Function.update] using h

lemma chordalLip_bddBelow (e : Link4 L T) (F : LipConfig4 L T β) :
    BddBelow { c : ℝ | 0 ≤ c ∧ ∀ (U : Config4 L T) (u w : SU2),
      |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤ c * su2ChordDist u w } :=
  ⟨0, fun _ hc => hc.1⟩

lemma chordalLip_nonneg (e : Link4 L T) (F : LipConfig4 L T β) : 0 ≤ chordalLip e F :=
  Real.sInf_nonneg fun _ hc => hc.1

lemma chordalLip_le (e : Link4 L T) (F : LipConfig4 L T β) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (U : Config4 L T) (u w : SU2),
      |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤ c * su2ChordDist u w) :
    chordalLip e F ≤ c :=
  csInf_le (chordalLip_bddBelow e F) ⟨hc, h⟩

lemma abs_sub_le_chordalLip (e : Link4 L T) (F : LipConfig4 L T β) (U : Config4 L T) (u w : SU2) :
    |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤
      chordalLip e F * su2ChordDist u w := by
  by_cases huw : u = w
  · subst huw; simp [(su2ChordDist_eq_zero_iff _ _).mpr rfl]
  · have hpos : 0 < su2ChordDist u w :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm fun h => huw ((su2ChordDist_eq_zero_iff u w).mp h))
    rw [← div_le_iff₀ hpos]
    exact le_csInf (chordalLip_nonempty e F) fun c hc => (div_le_iff₀ hpos).mpr (hc.2 U u w)

lemma isChordalLinkLip_chordalLip (F : LipConfig4 L T β) :
    IsChordalLinkLip F.toFun (fun e => chordalLip e F) := by
  refine ⟨fun e => chordalLip_nonneg e F, fun U V e hUV => ?_⟩
  have hU : Function.update U e (U e) = U := Function.update_eq_self e U
  have hV : Function.update U e (V e) = V := by
    funext l; by_cases hl : l = e
    · subst hl; simp
    · simp [Function.update, hl, hUV l hl]
  simpa [hU, hV] using abs_sub_le_chordalLip e F U (U e) (V e)

/-- Single-link conditional expectation as a linear map on `LipConfig4 L T β`. -/
def condMap (hL : 2 ≤ L) (hT : 2 ≤ T) (hβ : 0 ≤ β) (e : Link4 L T) :
    LipConfig4 L T β →ₗ[ℝ] LipConfig4 L T β where
  toFun F := ⟨singleLinkCond (wilsonAction4 β) e F.toFun,
    ⟨dobrushinUpdate (wilson4DMatrix (su2ChordalCoeff β / 4)) e (fun d => chordalLip d F),
      isChordalLinkLip_singleLinkCond_quarter hL hT hβ (isChordalLinkLip_chordalLip F) e⟩⟩
  map_add' F G := by
    ext U
    unfold singleLinkCond
    have hZ : 0 < singleLinkZ (wilsonAction4 (L := L) (T := T) β) e U :=
      singleLinkZ_pos (continuous_wilsonAction4 β).measurable (bounded_wilsonAction4 β) e U
    have hupd : Continuous (fun u : SU2 => Function.update U e u) :=
      continuous_pi fun l => by
        by_cases hl : l = e
        · subst hl; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hl] using continuous_const
    have hiF : Integrable (fun u : SU2 => F.toFun (Function.update U e u) *
        Real.exp (wilsonAction4 β (Function.update U e u))) su2Haar :=
      ((F.continuous.comp hupd).mul ((continuous_wilsonAction4 β).comp hupd).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiG : Integrable (fun u : SU2 => G.toFun (Function.update U e u) *
        Real.exp (wilsonAction4 β (Function.update U e u))) su2Haar :=
      ((G.continuous.comp hupd).mul ((continuous_wilsonAction4 β).comp hupd).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun u : SU2 => (F.toFun (Function.update U e u) + G.toFun (Function.update U e u)) *
        Real.exp (wilsonAction4 β (Function.update U e u))) =
        fun u => F.toFun (Function.update U e u) * Real.exp (wilsonAction4 β (Function.update U e u)) +
          G.toFun (Function.update U e u) * Real.exp (wilsonAction4 β (Function.update U e u)) :=
      funext fun u => add_mul _ _ _
    change (singleLinkZ (wilsonAction4 β) e U)⁻¹ *
      ∫ u, (F.toFun (Function.update U e u) + G.toFun (Function.update U e u)) *
        Real.exp (wilsonAction4 β (Function.update U e u)) ∂su2Haar =
      (singleLinkZ (wilsonAction4 β) e U)⁻¹ *
        ∫ u, F.toFun (Function.update U e u) * Real.exp (wilsonAction4 β (Function.update U e u)) ∂su2Haar +
      (singleLinkZ (wilsonAction4 β) e U)⁻¹ *
        ∫ u, G.toFun (Function.update U e u) * Real.exp (wilsonAction4 β (Function.update U e u)) ∂su2Haar
    rw [hpt, integral_add hiF hiG, mul_add]
  map_smul' a F := by
    ext U
    unfold singleLinkCond
    have hpt : (fun u : SU2 => a * F.toFun (Function.update U e u) *
        Real.exp (wilsonAction4 β (Function.update U e u))) =
        fun u => a * (F.toFun (Function.update U e u) * Real.exp (wilsonAction4 β (Function.update U e u))) :=
      funext fun u => mul_assoc a _ _
    change (singleLinkZ (wilsonAction4 β) e U)⁻¹ *
      ∫ u, a * F.toFun (Function.update U e u) *
        Real.exp (wilsonAction4 β (Function.update U e u)) ∂su2Haar = _
    rw [hpt, MeasureTheory.integral_const_mul]; simp only [RingHom.id_apply]; change _ = a * _; ring

/-- Local `L²` gradient seminorm `gNorm e F = √(3 * ‖F - cond e F‖²)` (bounded by `chordalLip e F`
via `su2_vmf_poincare_three_lip_scaled`!). -/
def gNorm (hL : 2 ≤ L) (hT : 2 ≤ T) (hβ : 0 ≤ β) (e : Link4 L T) (F : LipConfig4 L T β) : ℝ :=
  Real.sqrt (3 * ‖F - condMap hL hT hβ e F‖ ^ 2)

end LipConfig4

/-- **Literal Finite-Volume 4D `SU(2)` `GlauberW1System` Instantiation (`ρ = 3`, `C = β / 4`):**
Instantiates `GlauberW1System (Link4 L T) (LipConfig4 L T β)` on EVERY 4D periodic torus (`L, T ≥ 2`)
and EVERY `β ≥ 0` using:
- `su2_vmf_poincare_three_lip_scaled` (`ρ = 3` conditional `S³` vMF Poincaré inequality), and
- `su2_boltzmann_chordal_w1_quarter_scaled` (our literal `su2Haar` all-angle `W₁ ≤ 1/4` contraction),
giving `C = wilson4DMatrix (su2ChordalCoeff β / 4)` directly for `wilson4D_su2_chordal_poincare_uniform`
and `wilson4D_su2_chordal_cov_decay` across `0 < β < 2 / 9`! -/
def glauberW1System_su2_c1_instantiation (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β) :
    GlauberW1System (Link4 L T) (LipConfig4 L T β) where
  vac := LipConfig4.vac
  vac_norm := by
    have hsq : ‖(LipConfig4.vac : LipConfig4 L T β)‖ ^ 2 = 1 := by
      rw [LipConfig4.norm_sq_eq, wilsonExpect4_eq_gibbsExpect]
      simpa [LipConfig4.vac] using gibbsExpect_const (S := wilsonAction4 (L := L) (T := T) β)
        (LipConfig4.continuous_wilsonAction4 β).measurable (LipConfig4.bounded_wilsonAction4 β) (1 : ℝ)
    nlinarith [norm_nonneg (LipConfig4.vac : LipConfig4 L T β)]
  cond := LipConfig4.condMap hL hT hβ
  cond_vac e := by
    ext U; change (singleLinkZ (wilsonAction4 β) e U)⁻¹ *
      ∫ u, (1 : ℝ) * Real.exp (wilsonAction4 β (Function.update U e u)) ∂su2Haar = 1
    have hZ := singleLinkZ_pos (LipConfig4.continuous_wilsonAction4 (L := L) (T := T) β).measurable
      (LipConfig4.bounded_wilsonAction4 β) e U
    simp_rw [one_mul]
    exact inv_mul_cancel₀ hZ.ne'
  cond_symm e F G := by
    rw [LipConfig4.inner_eq, LipConfig4.inner_eq, wilsonExpect4_eq_gibbsExpect, wilsonExpect4_eq_gibbsExpect]
    have hSm := (LipConfig4.continuous_wilsonAction4 (L := L) (T := T) β).measurable
    have hSb := LipConfig4.bounded_wilsonAction4 (L := L) (T := T) β
    have hE1 : gibbsExpect (wilsonAction4 β)
        (fun U => singleLinkCond (wilsonAction4 β) e F.toFun U * G.toFun U) =
      gibbsExpect (wilsonAction4 β)
        (fun U => singleLinkCond (wilsonAction4 β) e G.toFun U * singleLinkCond (wilsonAction4 β) e F.toFun U) := by
      have hcomm : (fun U => singleLinkCond (wilsonAction4 β) e F.toFun U * G.toFun U) =
          fun U => G.toFun U * singleLinkCond (wilsonAction4 β) e F.toFun U := funext fun U => mul_comm _ _
      rw [hcomm]
      exact (gibbsExpect_singleLinkCond_mul hSm hSb G.continuous.measurable G.bounded
        (LipConfig4.condMap hL hT hβ e F).continuous.measurable (LipConfig4.condMap hL hT hβ e F).bounded
        e (fun U u => singleLinkCond_update_indep _ _ _ _ _)).symm
    have hE2 : gibbsExpect (wilsonAction4 β)
        (fun U => F.toFun U * singleLinkCond (wilsonAction4 β) e G.toFun U) =
      gibbsExpect (wilsonAction4 β)
        (fun U => singleLinkCond (wilsonAction4 β) e F.toFun U * singleLinkCond (wilsonAction4 β) e G.toFun U) :=
      (gibbsExpect_singleLinkCond_mul hSm hSb F.continuous.measurable F.bounded
        (LipConfig4.condMap hL hT hβ e G).continuous.measurable (LipConfig4.condMap hL hT hβ e G).bounded
        e (fun U u => singleLinkCond_update_indep _ _ _ _ _)).symm
    change gibbsExpect (wilsonAction4 β) (fun U => singleLinkCond (wilsonAction4 β) e F.toFun U * G.toFun U) =
      gibbsExpect (wilsonAction4 β) (fun U => F.toFun U * singleLinkCond (wilsonAction4 β) e G.toFun U)
    rw [hE1, hE2]
    congr 1; funext U; ring
  cond_idem e F := by
    ext U
    change singleLinkCond (wilsonAction4 β) e (singleLinkCond (wilsonAction4 β) e F.toFun) U =
      singleLinkCond (wilsonAction4 β) e F.toFun U
    have hind : ∀ u : SU2, singleLinkCond (wilsonAction4 β) e F.toFun (Function.update U e u) =
        singleLinkCond (wilsonAction4 β) e F.toFun U := fun u => singleLinkCond_update_indep _ _ _ _ _
    conv_lhs => rw [singleLinkCond]
    simp_rw [hind]
    rw [MeasureTheory.integral_const_mul]
    have hZ := singleLinkZ_pos (LipConfig4.continuous_wilsonAction4 (L := L) (T := T) β).measurable
      (LipConfig4.bounded_wilsonAction4 β) e U
    change (singleLinkZ (wilsonAction4 β) e U)⁻¹ *
      (singleLinkCond (wilsonAction4 β) e F.toFun U * singleLinkZ (wilsonAction4 β) e U) = _
    field_simp [hZ.ne']
  gNorm := LipConfig4.gNorm hL hT hβ
  gNorm_nonneg e F := Real.sqrt_nonneg _
  ρ := 3
  ρ_pos := by norm_num
  cond_poincare e F := by
    unfold LipConfig4.gNorm
    rw [Real.sq_sqrt (by positivity)]; ring_nf; exact le_rfl
  lip := LipConfig4.chordalLip
  lip_nonneg := LipConfig4.chordalLip_nonneg
  lip_add e F G := by
    refine LipConfig4.chordalLip_le e (F + G) (add_nonneg (LipConfig4.chordalLip_nonneg e F) (LipConfig4.chordalLip_nonneg e G))
      fun U u w => ?_
    change |(F.toFun (Function.update U e u) + G.toFun (Function.update U e u)) -
      (F.toFun (Function.update U e w) + G.toFun (Function.update U e w))| ≤ _
    calc |(F.toFun (Function.update U e u) + G.toFun (Function.update U e u)) -
            (F.toFun (Function.update U e w) + G.toFun (Function.update U e w))|
        = |(F.toFun (Function.update U e u) - F.toFun (Function.update U e w)) +
            (G.toFun (Function.update U e u) - G.toFun (Function.update U e w))| := by ring_nf
      _ ≤ |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| +
            |G.toFun (Function.update U e u) - G.toFun (Function.update U e w)| := abs_add_le _ _
      _ ≤ LipConfig4.chordalLip e F * su2ChordDist u w + LipConfig4.chordalLip e G * su2ChordDist u w :=
          add_le_add (LipConfig4.abs_sub_le_chordalLip e F U u w) (LipConfig4.abs_sub_le_chordalLip e G U u w)
      _ = (LipConfig4.chordalLip e F + LipConfig4.chordalLip e G) * su2ChordDist u w := by ring
  lip_smul e {a} ha F := by
    refine LipConfig4.chordalLip_le e (a • F) (mul_nonneg ha (LipConfig4.chordalLip_nonneg e F))
      fun U u w => ?_
    change |a * F.toFun (Function.update U e u) - a * F.toFun (Function.update U e w)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left (LipConfig4.abs_sub_le_chordalLip e F U u w) ha
  lip_sub_vac e F c := by
    unfold LipConfig4.chordalLip
    congr 1; ext a
    refine and_congr_right fun _ => forall₃_congr fun U u w => ?_
    change |(F.toFun (Function.update U e u) - c * 1) - (F.toFun (Function.update U e w) - c * 1)| ≤ _ ↔ _
    ring_nf
  gNorm_le_lip e F := by
    unfold LipConfig4.gNorm
    refine Real.sqrt_le_iff.mpr ⟨LipConfig4.chordalLip_nonneg e F, ?_⟩
    rw [LipConfig4.norm_sq_eq, wilsonExpect4_eq_gibbsExpect]
    have hSm := (LipConfig4.continuous_wilsonAction4 (L := L) (T := T) β).measurable
    have hSb := LipConfig4.bounded_wilsonAction4 (L := L) (T := T) β
    set D : LipConfig4 L T β := F - LipConfig4.condMap hL hT hβ e F
    have hD2_meas : Measurable (fun U => (D.toFun U) ^ 2) := (D.continuous.pow 2).measurable
    have hD2_bd : ∃ M : ℝ, ∀ U, |(D.toFun U) ^ 2| ≤ M := by
      obtain ⟨MD, hMD⟩ := D.bounded
      exact ⟨MD ^ 2, fun U => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMD U) 2⟩
    have hcond_eq : gibbsExpect (wilsonAction4 β) (fun U => (D.toFun U) ^ 2) =
        gibbsExpect (wilsonAction4 β) (singleLinkCond (wilsonAction4 β) e (fun U => (D.toFun U) ^ 2)) :=
      (gibbsExpect_singleLinkCond hSm hSb hD2_meas hD2_bd e).symm
    have hpt_le : ∀ U : Config4 L T,
        singleLinkCond (wilsonAction4 β) e (fun V => (D.toFun V) ^ 2) U ≤
          (1 / 3 : ℝ) * (LipConfig4.chordalLip e F) ^ 2 := by
      intro U
      rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e (fun V => (D.toFun V) ^ 2) U]
      have hvar_eq : su2Expect (fun k => β * stapleSum4 U e k) (fun u => (D.toFun (Function.update U e u)) ^ 2) =
          su2Var (fun k => β * stapleSum4 U e k) (fun u => F.toFun (Function.update U e u)) := by
        unfold su2Var
        congr 1; funext u
        change (F.toFun (Function.update U e u) -
          singleLinkCond (wilsonAction4 β) e F.toFun (Function.update U e u)) ^ 2 = _
        rw [singleLinkCond_update_indep, singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F.toFun U]
      rw [hvar_eq]
      exact su2_vmf_poincare_three_lip_scaled _ (LipConfig4.chordalLip_nonneg e F)
        (fun u w => LipConfig4.abs_sub_le_chordalLip e F U u w)
    have hle : gibbsExpect (wilsonAction4 β) (fun U => (D.toFun U) ^ 2) ≤
        (1 / 3 : ℝ) * (LipConfig4.chordalLip e F) ^ 2 := by
      rw [hcond_eq]
      have hconst := gibbsExpect_const hSm hSb ((1 / 3 : ℝ) * (LipConfig4.chordalLip e F) ^ 2)
      rw [← hconst]; unfold gibbsExpect
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (gibbsPartition_pos hSm hSb).le)
      have hcont_c : Continuous (singleLinkCond (wilsonAction4 β) e (fun V => (D.toFun V) ^ 2)) :=
        continuous_singleLinkCond_gen (LipConfig4.continuous_wilsonAction4 β) (D.continuous.pow 2) e
      refine integral_mono
        ((hcont_c.mul (LipConfig4.continuous_wilsonAction4 β).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (LipConfig4.continuous_wilsonAction4 β).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt_le U) (Real.exp_pos _).le
    linarith
  C := wilson4DMatrix (su2ChordalCoeff β / 4)
  C_nonneg e d := wilson4DMatrix_nonneg (by unfold su2ChordalCoeff; positivity) e d
  C_diag := wilson4DMatrix_diag _
  C_symm e d := wilson4DMatrix_symm _ e d
  cond_lip_self e F := by
    refine le_antisymm (LipConfig4.chordalLip_le e _ le_rfl fun U u w => ?_) (LipConfig4.chordalLip_nonneg _ _)
    change |singleLinkCond (wilsonAction4 β) e F.toFun (Function.update U e u) -
      singleLinkCond (wilsonAction4 β) e F.toFun (Function.update U e w)| ≤ _
    rw [singleLinkCond_update_indep, singleLinkCond_update_indep, sub_self, abs_zero, zero_mul]
  cond_lip_other e d F hde := by
    have hlip := isChordalLinkLip_singleLinkCond_quarter hL hT hβ (LipConfig4.isChordalLinkLip_chordalLip F) e
    refine LipConfig4.chordalLip_le d _
      (add_nonneg (LipConfig4.chordalLip_nonneg d F)
        (mul_nonneg (wilson4DMatrix_nonneg (by unfold su2ChordalCoeff; positivity) e d)
          (LipConfig4.chordalLip_nonneg e F))) fun U u w => ?_
    change |singleLinkCond (wilsonAction4 β) e F.toFun (Function.update U d u) -
      singleLinkCond (wilsonAction4 β) e F.toFun (Function.update U d w)| ≤ _
    have hstep := hlip.2 (Function.update U d u) (Function.update U d w) d fun l hl => by simp [Function.update, hl]
    simpa [dobrushinUpdate, hde, Function.update] using hstep
  finLip := by
    refine ⟨2, by norm_num, fun F hF_orth => ?_⟩
    have hmean0 : wilsonExpect4 L T β F.toFun = 0 := by
      have h := hF_orth
      rw [LipConfig4.inner_eq] at h
      simpa [LipConfig4.vac] using h
    have hosc : ∀ U V : Config4 L T, |F.toFun U - F.toFun V| ≤ 2 * ∑ e : Link4 L T, LipConfig4.chordalLip e F := by
      intro U V
      calc |F.toFun U - F.toFun V|
          ≤ ∑ e : Link4 L T, LipConfig4.chordalLip e F * su2ChordDist (U e) (V e) :=
            isChordalLinkLip_abs_sub_le (LipConfig4.isChordalLinkLip_chordalLip F) U V
        _ ≤ ∑ e : Link4 L T, LipConfig4.chordalLip e F * 2 :=
            Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left (su2ChordDist_le_two (U e) (V e)) (LipConfig4.chordalLip_nonneg e F)
        _ = 2 * ∑ e : Link4 L T, LipConfig4.chordalLip e F := by rw [← Finset.sum_mul, mul_comm]
    have hSm := (LipConfig4.continuous_wilsonAction4 (L := L) (T := T) β).measurable
    have hSb := LipConfig4.bounded_wilsonAction4 (L := L) (T := T) β
    have hF_bd : ∀ U : Config4 L T, |F.toFun U| ≤ 2 * ∑ e : Link4 L T, LipConfig4.chordalLip e F := by
      intro U
      have hsub := gibbsExpect_sub_le_of_osc hSm hSb F.continuous.measurable F.bounded hosc U
      rw [← wilsonExpect4_eq_gibbsExpect, hmean0, sub_zero] at hsub
      exact hsub
    set B : ℝ := 2 * ∑ e : Link4 L T, LipConfig4.chordalLip e F
    have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => LipConfig4.chordalLip_nonneg e F)
    have hnorm_sq : ‖F‖ ^ 2 ≤ B ^ 2 := by
      rw [LipConfig4.norm_sq_eq, wilsonExpect4_eq_gibbsExpect]
      have hle := abs_gibbsExpect_le hSm hSb (F.continuous.pow 2).measurable (M := B ^ 2) fun U => by
        change |F.toFun U ^ 2| ≤ B ^ 2
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hF_bd U) 2
      exact (le_abs_self _).trans hle
    nlinarith [norm_nonneg F]

/-- Corollary: literal 4D `SU(2)` uniform-in-volume `L²` Poincaré gap across ALL `0 < β < 2 / 9`
obtained directly by plugging `glauberW1System_su2_c1_instantiation` into `wilson4D_su2_chordal_poincare_uniform`! -/
theorem wilson4D_su2_literal_poincare_uniform (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 2 / 9)
    (F : LipConfig4 L T β) :
    let S := glauberW1System_su2_c1_instantiation L T hL hT hβ0.le
    S.var F ≤ (1 / su2ChordalPoincareGap4D β) * ∑ e : Link4 L T, (S.gNorm e F) ^ 2 :=
  wilson4D_su2_chordal_poincare_uniform hβ0 hβ1
    (glauberW1System_su2_c1_instantiation L T hL hT hβ0.le) rfl (fun _ _ => rfl) F

end LiteralGlauberW1System

/-! ## Section 3: Bhatia–Davis Optimal-Kink Decimated Contraction & Quartic Certificates -/

section BhatiaDavisContraction

/-- Directional variance bound `su2Var V (qdot · W) ≤ (1 / 4) * qnormSq W` directly from
`su2_boltzmann_chordal_cov_le_quarter`! -/
private lemma su2_boltzmann_directional_var_le_quarter (V W : Fin 4 → ℝ) :
    su2Var V (fun u => qdot u.1 W) ≤ (1 / 4 : ℝ) * qnormSq W := by
  by_cases hW0 : qnormSq W = 0
  · have hW : W = 0 := funext fun k => by
      unfold qnormSq qdot at hW0; simp only [← sq] at hW0
      have hsq : W k ^ 2 = 0 := by
        fin_cases k
        · change W 0 ^ 2 = 0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
        · change W 1 ^ 2 = 0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
        · change W 2 ^ 2 = 0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
        · change W 3 ^ 2 = 0; nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
      exact sq_eq_zero_iff.mp hsq
    subst hW
    have hdot0 : (fun u : SU2 => qdot u.1 0) = fun _ => 0 := funext fun u => by unfold qdot; simp
    rw [hdot0, hW0, mul_zero]; unfold su2Var su2Expect; simp
  · have hW_pos : 0 < qnormSq W := lt_of_le_of_ne (qnormSq_nonneg W) (Ne.symm hW0)
    set r : ℝ := Real.sqrt (qnormSq W)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hW_pos
    have hr2 : r ^ 2 = qnormSq W := Real.sq_sqrt hW_pos.le
    let f : SU2 → ℝ := fun u => qdot u.1 W / r
    have hf' : IsChordalLip1 f := fun u w => by
      dsimp only [f]; rw [← sub_div, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
      have hlin : qdot u.1 W - qdot w.1 W = qdot (u.1 - w.1) W := by
        unfold qdot; simp only [Pi.sub_apply]; ring
      rw [hlin]
      have hsq : |qdot (u.1 - w.1) W| ^ 2 ≤ (su2ChordDist u w * r) ^ 2 := by
        rw [sq_abs, mul_pow, hr2, su2ChordDist, su2ChordSq, Real.sq_sqrt (qnormSq_nonneg _)]
        exact qdot_sq_le (u.1 - w.1) W
      have hcd_nn : 0 ≤ su2ChordDist u w := Real.sqrt_nonneg _
      nlinarith [abs_nonneg (qdot (u.1 - w.1) W), mul_nonneg hcd_nn hr_pos.le]
    have hcov := su2_boltzmann_chordal_cov_le_quarter V W hf'
    have hZ := su2Z_pos_local V
    have hEf : su2Expect V f = su2Expect V (fun u => qdot u.1 W) / r := by
      unfold su2Expect f
      rw [show (fun u : SU2 => qdot u.1 W / r * Real.exp (qdot u.1 V)) =
            fun u => (1 / r) * (qdot u.1 W * Real.exp (qdot u.1 V)) by funext u; ring,
          MeasureTheory.integral_const_mul]; ring
    have hcov_eq : su2Expect V (fun u => (f u - su2Expect V f) *
          (qdot u.1 W - su2Expect V (fun v => qdot v.1 W))) =
        su2Var V (fun u => qdot u.1 W) / r := by
      rw [hEf]; set mW := su2Expect V (fun v => qdot v.1 W)
      have hpt : (fun u : SU2 => (f u - mW / r) * (qdot u.1 W - mW) * Real.exp (qdot u.1 V)) =
          fun u => (1 / r) * ((qdot u.1 W - mW) ^ 2 * Real.exp (qdot u.1 V)) := by
        funext u; dsimp only [f]; ring
      change (∫ u, (f u - mW / r) * (qdot u.1 W - mW) * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V =
        (∫ u, (qdot u.1 W - mW) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V / r
      rw [hpt, MeasureTheory.integral_const_mul]; ring
    rw [hcov_eq] at hcov
    have hle := (le_abs_self _).trans hcov
    rw [div_le_iff₀ hr_pos] at hle
    calc su2Var V (fun u => qdot u.1 W) ≤ (1 / 4 : ℝ) * r * r := hle
      _ = (1 / 4 : ℝ) * qnormSq W := by rw [mul_assoc, ← sq, hr2]

/-- Cauchy–Schwarz on `su2Expect V` for continuous observables. -/
private lemma su2Expect_cs_le (V : Fin 4 → ℝ) {A B : SU2 → ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    (su2Expect V (fun u => A u * B u)) ^ 2 ≤
      su2Expect V (fun u => A u ^ 2) * su2Expect V (fun u => B u ^ 2) := by
  have hZ := su2Z_pos_local V
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * su2Expect V (fun u => A u ^ 2) +
      2 * s * su2Expect V (fun u => A u * B u) + su2Expect V (fun u => B u ^ 2) := fun s => by
    have hnn : 0 ≤ su2Expect V (fun u => (s * A u + B u) ^ 2) :=
      div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ.le
    have hpt : (fun u : SU2 => (s * A u + B u) ^ 2 * Real.exp (qdot u.1 V)) =
        fun u => (s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 V)) +
          2 * s * (A u * B u * Real.exp (qdot u.1 V))) + B u ^ 2 * Real.exp (qdot u.1 V) := by
      funext u; ring
    have hi1 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 V))) su2Haar :=
      (continuous_const.mul ((hA.pow 2).mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => 2 * s * (A u * B u * Real.exp (qdot u.1 V))) su2Haar :=
      (continuous_const.mul ((hA.mul hB).mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun u : SU2 => B u ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
      ((hB.pow 2).mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold su2Expect at hnn ⊢
    have hi12 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (qdot u.1 V)) +
        2 * s * (A u * B u * Real.exp (qdot u.1 V))) su2Haar := hi1.add hi2
    rw [hpt, int_add_sf hi12 hi3, int_add_sf hi1 hi2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    have hrew : (s ^ 2 * (∫ u, A u ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) +
        2 * s * (∫ u, A u * B u * Real.exp (qdot u.1 V) ∂su2Haar) +
        ∫ u, B u ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V =
      s ^ 2 * ((∫ u, A u ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V) +
      2 * s * ((∫ u, A u * B u * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V) +
      (∫ u, B u ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V := by ring
    linarith
  by_cases hA0 : su2Expect V (fun u => A u ^ 2) = 0
  · have hlin : ∀ s : ℝ, 0 ≤ 2 * s * su2Expect V (fun u => A u * B u) +
        su2Expect V (fun u => B u ^ 2) := fun s => by simpa [hA0] using hquad s
    have hzero : su2Expect V (fun u => A u * B u) = 0 := by
      by_contra hne
      have := hlin (-(su2Expect V (fun u => B u ^ 2) + 1) / (2 * su2Expect V (fun u => A u * B u)))
      have hrew : 2 * (-(su2Expect V (fun u => B u ^ 2) + 1) / (2 * su2Expect V (fun u => A u * B u))) *
          su2Expect V (fun u => A u * B u) + su2Expect V (fun u => B u ^ 2) = -1 := by
        field_simp [hne]; ring
      linarith
    rw [hzero, hA0]; norm_num
  · have hApos : 0 < su2Expect V (fun u => A u ^ 2) :=
      lt_of_le_of_ne (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ.le)
        (Ne.symm hA0)
    have hmin := hquad (-su2Expect V (fun u => A u * B u) / su2Expect V (fun u => A u ^ 2))
    have hrew : (-su2Expect V (fun u => A u * B u) / su2Expect V (fun u => A u ^ 2)) ^ 2 *
          su2Expect V (fun u => A u ^ 2) +
        2 * (-su2Expect V (fun u => A u * B u) / su2Expect V (fun u => A u ^ 2)) *
          su2Expect V (fun u => A u * B u) + su2Expect V (fun u => B u ^ 2) =
        (su2Expect V (fun u => A u ^ 2) * su2Expect V (fun u => B u ^ 2) -
          su2Expect V (fun u => A u * B u) ^ 2) / su2Expect V (fun u => A u ^ 2) := by
      field_simp [hApos.ne']; ring
    rw [hrew, div_nonneg_iff] at hmin
    rcases hmin with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith

/-- **Bhatia–Davis Optimal-Kink Covariance Perturbation Bound (`bhatia_davis_cov_bound`)**:
If `Φ u = c + qdot u.1 V + δ u` with `-E ≤ δ u ≤ 0` (`E ≥ 0`), `|Cov_V(f, g)| ≤ A_max`,
`√(Var_V f * Var_V g) ≤ B_max`, and `(1 - exp(-E)) * B_max ≤ (1 + exp(-E)) * A_max`, then:
`|Cov_Φ(f, g)| ≤ ((exp E + 1) / 2) * A_max + ((exp E - 1) / 2) * B_max`! -/
theorem bhatia_davis_cov_bound (c E A_max B_max : ℝ) (V : Fin 4 → ℝ) {Φ δ f g : SU2 → ℝ}
    (hE : 0 ≤ E) (_hΦ : Continuous Φ) (hδ_cont : Continuous δ)
    (hf : Continuous f) (hg : Continuous g)
    (hdec : ∀ u : SU2, Φ u = c + qdot u.1 V + δ u)
    (hδ : ∀ u : SU2, -E ≤ δ u ∧ δ u ≤ 0)
    (hA : |su2Expect V (fun u => (f u - su2Expect V f) * (g u - su2Expect V g))| ≤ A_max)
    (hB : Real.sqrt (su2Var V f * su2Var V g) ≤ B_max)
    (hAB : (1 - Real.exp (-E)) * B_max ≤ (1 + Real.exp (-E)) * A_max) :
    |su2TiltedExpect Φ (fun u => (f u - su2TiltedExpect Φ f) * (g u - su2TiltedExpect Φ g))| ≤
      ((Real.exp E + 1) / 2) * A_max + ((Real.exp E - 1) / 2) * B_max := by
  have hZV := su2Z_pos_local V
  set m : ℝ := Real.exp (-E)
  have hm_pos : 0 < m := Real.exp_pos (-E)
  have hm_le1 : m ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set Zδ : ℝ := su2Expect V (fun u => Real.exp (δ u))
  have hZδ_ge : m ≤ Zδ := by
    have hconst : su2Expect V (fun _ => m) = m := by
      unfold su2Expect; rw [MeasureTheory.integral_const_mul]; exact mul_div_cancel_right₀ _ hZV.ne'
    rw [← hconst]; unfold Zδ su2Expect
    refine div_le_div_of_nonneg_right (integral_mono
      ((continuous_const.mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hδ_cont.rexp.mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun u => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hδ u).1) (Real.exp_pos _).le) hZV.le
  have hZδ_le : Zδ ≤ 1 := by
    have hconst : su2Expect V (fun _ => (1 : ℝ)) = 1 := by
      unfold su2Expect; simp only [one_mul]; exact div_self hZV.ne'
    rw [← hconst]; unfold Zδ su2Expect
    refine div_le_div_of_nonneg_right (integral_mono
      ((hδ_cont.rexp.mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun u => mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (hδ u).2) (Real.exp_pos _).le) hZV.le
  have hZδ_pos : 0 < Zδ := lt_of_lt_of_le hm_pos hZδ_ge
  let w : SU2 → ℝ := fun u => Real.exp (δ u) / Zδ
  have hw_cont : Continuous w := hδ_cont.rexp.div_const Zδ
  have hw_lo : ∀ u, m / Zδ ≤ w u := fun u => div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hδ u).1) hZδ_pos.le
  have hw_hi : ∀ u, w u ≤ 1 / Zδ := fun u => div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (hδ u).2) hZδ_pos.le
  have hw_mean : su2Expect V w = 1 := by
    unfold su2Expect w
    rw [show (fun u : SU2 => Real.exp (δ u) / Zδ * Real.exp (qdot u.1 V)) =
          fun u => (1 / Zδ) * (Real.exp (δ u) * Real.exp (qdot u.1 V)) by funext u; ring,
        MeasureTheory.integral_const_mul]
    have hZδ_eq : ∫ u : SU2, Real.exp (δ u) * Real.exp (qdot u.1 V) ∂su2Haar = Zδ * su2Z V :=
      (div_mul_cancel₀ _ hZV.ne').symm
    rw [hZδ_eq]; field_simp [hZδ_pos.ne', hZV.ne']
  have htilted_eq : ∀ (h : SU2 → ℝ), su2TiltedExpect Φ h = su2Expect V (fun u => w u * h u) := by
    intro h
    have hexp_Φ : ∀ u, Real.exp (Φ u) = Real.exp c * (Real.exp (δ u) * Real.exp (qdot u.1 V)) := fun u => by
      rw [hdec u, Real.exp_add, Real.exp_add]; ring
    have hZΦ : su2TiltedZ Φ = Real.exp c * (Zδ * su2Z V) := by
      unfold su2TiltedZ; simp_rw [hexp_Φ]; rw [MeasureTheory.integral_const_mul]
      congr 1; exact (div_mul_cancel₀ _ hZV.ne').symm
    unfold su2TiltedExpect su2Expect w
    rw [hZΦ]
    have hnum : (fun u : SU2 => h u * Real.exp (Φ u)) =
        fun u => Real.exp c * (Real.exp (δ u) * h u * Real.exp (qdot u.1 V)) := funext fun u => by
      rw [hexp_Φ u]; ring
    have hnum2 : (fun u : SU2 => Real.exp (δ u) / Zδ * h u * Real.exp (qdot u.1 V)) =
        fun u => (1 / Zδ) * (Real.exp (δ u) * h u * Real.exp (qdot u.1 V)) := funext fun u => by ring
    rw [hnum, hnum2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hcpos : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
    field_simp [hcpos, hZδ_pos.ne', hZV.ne']
  let f0 : SU2 → ℝ := fun u => f u - su2Expect V f
  let g0 : SU2 → ℝ := fun u => g u - su2Expect V g
  have hf0_cont : Continuous f0 := hf.sub continuous_const
  have hg0_cont : Continuous g0 := hg.sub continuous_const
  have hsu2_lin : ∀ (a b : ℝ) (h1 h2 : SU2 → ℝ), Continuous h1 → Continuous h2 →
      su2Expect V (fun u => a * h1 u + b * h2 u) = a * su2Expect V h1 + b * su2Expect V h2 := by
    intro a b h1 h2 hc1 hc2
    unfold su2Expect
    have hpt : (fun u : SU2 => (a * h1 u + b * h2 u) * Real.exp (qdot u.1 V)) =
        fun u => a * (h1 u * Real.exp (qdot u.1 V)) + b * (h2 u * Real.exp (qdot u.1 V)) := funext fun u => by ring
    have hi1 : Integrable (fun u : SU2 => a * (h1 u * Real.exp (qdot u.1 V))) su2Haar :=
      (continuous_const.mul (hc1.mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => b * (h2 u * Real.exp (qdot u.1 V))) su2Haar :=
      (continuous_const.mul (hc2.mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, int_add_sf hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
  have hf0_mean : su2Expect V f0 = 0 := by
    have := hsu2_lin 1 (-su2Expect V f) f (fun _ => 1) hf continuous_const
    have h1 : su2Expect V (fun _ => (1 : ℝ)) = 1 := by unfold su2Expect; simp only [one_mul]; exact div_self hZV.ne'
    have heq : (fun u => 1 * f u + -su2Expect V f * (1 : ℝ)) = f0 := funext fun u => by dsimp only [f0]; ring
    rw [heq, h1] at this; linarith
  have hg0_mean : su2Expect V g0 = 0 := by
    have := hsu2_lin 1 (-su2Expect V g) g (fun _ => 1) hg continuous_const
    have h1 : su2Expect V (fun _ => (1 : ℝ)) = 1 := by unfold su2Expect; simp only [one_mul]; exact div_self hZV.ne'
    have heq : (fun u => 1 * g u + -su2Expect V g * (1 : ℝ)) = g0 := funext fun u => by dsimp only [g0]; ring
    rw [heq, h1] at this; linarith
  set df : ℝ := su2Expect V (fun u => w u * f0 u)
  set dg : ℝ := su2Expect V (fun u => w u * g0 u)
  have hEfΦ : su2TiltedExpect Φ f - su2Expect V f = df := by
    rw [htilted_eq f]
    have := hsu2_lin 1 (su2Expect V f) (fun u => w u * f0 u) w (hw_cont.mul hf0_cont) hw_cont
    have heq : (fun u => 1 * (w u * f0 u) + su2Expect V f * w u) = fun u => w u * f u := funext fun u => by
      dsimp only [f0]; ring
    rw [heq, hw_mean] at this; dsimp only [df]; linarith
  have hEgΦ : su2TiltedExpect Φ g - su2Expect V g = dg := by
    rw [htilted_eq g]
    have := hsu2_lin 1 (su2Expect V g) (fun u => w u * g0 u) w (hw_cont.mul hg0_cont) hw_cont
    have heq : (fun u => 1 * (w u * g0 u) + su2Expect V g * w u) = fun u => w u * g u := funext fun u => by
      dsimp only [g0]; ring
    rw [heq, hw_mean] at this; dsimp only [dg]; linarith
  have hcov_id : su2TiltedExpect Φ (fun u => (f u - su2TiltedExpect Φ f) * (g u - su2TiltedExpect Φ g)) =
      su2Expect V (fun u => w u * (f0 u * g0 u)) - df * dg := by
    rw [htilted_eq]
    have hpt : (fun u : SU2 => w u * ((f u - su2TiltedExpect Φ f) * (g u - su2TiltedExpect Φ g))) =
        fun u => 1 * (w u * (f0 u * g0 u)) +
          1 * ((-dg) * (w u * f0 u) + 1 * ((-df) * (w u * g0 u) + (df * dg) * w u)) := funext fun u => by
      have hf' : f u - su2TiltedExpect Φ f = f0 u - df := by dsimp only [f0]; linarith [hEfΦ]
      have hg' : g u - su2TiltedExpect Φ g = g0 u - dg := by dsimp only [g0]; linarith [hEgΦ]
      rw [hf', hg']; ring
    have h0 := hsu2_lin 1 1 (fun u => w u * (f0 u * g0 u))
      (fun u => (-dg) * (w u * f0 u) + 1 * ((-df) * (w u * g0 u) + (df * dg) * w u))
      (hw_cont.mul (hf0_cont.mul hg0_cont))
      ((continuous_const.mul (hw_cont.mul hf0_cont)).add
        (continuous_const.mul ((continuous_const.mul (hw_cont.mul hg0_cont)).add (continuous_const.mul hw_cont))))
    have h1 := hsu2_lin (-dg) 1 (fun u => w u * f0 u)
      (fun u => (-df) * (w u * g0 u) + (df * dg) * w u) (hw_cont.mul hf0_cont)
      ((continuous_const.mul (hw_cont.mul hg0_cont)).add (continuous_const.mul hw_cont))
    have h2 := hsu2_lin (-df) (df * dg) (fun u => w u * g0 u) w (hw_cont.mul hg0_cont) hw_cont
    rw [hpt, h0, h1, h2, hw_mean]; change 1 * _ + 1 * (-dg * df + 1 * (-df * dg + df * dg * 1)) = _; ring
  -- Optimal-kink shift c₀ = (1 + m) / (2 * Zδ)
  set c0 : ℝ := (1 + m) / (2 * Zδ)
  have hshift : su2Expect V (fun u => w u * (f0 u * g0 u)) =
      c0 * su2Expect V (fun u => f0 u * g0 u) +
      su2Expect V (fun u => (w u - c0) * (f0 u * g0 u)) := by
    have := hsu2_lin c0 1 (fun u => f0 u * g0 u) (fun u => (w u - c0) * (f0 u * g0 u))
      (hf0_cont.mul hg0_cont) ((hw_cont.sub continuous_const).mul (hf0_cont.mul hg0_cont))
    have heq : (fun u => c0 * (f0 u * g0 u) + 1 * ((w u - c0) * (f0 u * g0 u))) =
        fun u => w u * (f0 u * g0 u) := funext fun u => by ring
    rw [heq] at this; linarith
  have habs_fg : su2Expect V (fun u => |f0 u| * |g0 u|) ≤ B_max := by
    have hcs := su2Expect_cs_le V hf0_cont.abs hg0_cont.abs
    have hsq1 : (fun u => |f0 u| ^ 2) = fun u => f0 u ^ 2 := funext fun u => sq_abs _
    have hsq2 : (fun u => |g0 u| ^ 2) = fun u => g0 u ^ 2 := funext fun u => sq_abs _
    rw [hsq1, hsq2] at hcs
    have hnn : 0 ≤ su2Expect V (fun u => |f0 u| * |g0 u|) :=
      div_nonneg (integral_nonneg fun u => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le) hZV.le
    exact ((Real.le_sqrt hnn (mul_nonneg (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZV.le)
      (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZV.le))).mpr hcs).trans hB
  have hrem_bd : |su2Expect V (fun u => (w u - c0) * (f0 u * g0 u))| ≤ ((1 - m) / (2 * Zδ)) * B_max := by
    have hbound_u : ∀ u, |(w u - c0) * (f0 u * g0 u)| ≤ ((1 - m) / (2 * Zδ)) * (|f0 u| * |g0 u|) := fun u => by
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      rw [abs_le]
      have h1 := hw_lo u; have h2 := hw_hi u
      dsimp only [c0]
      constructor <;> [linarith [show m / Zδ - (1 + m) / (2 * Zδ) = -((1 - m) / (2 * Zδ)) by ring];
                       linarith [show 1 / Zδ - (1 + m) / (2 * Zδ) = (1 - m) / (2 * Zδ) by ring]]
    unfold su2Expect
    rw [abs_div, abs_of_pos hZV]
    have hint_le : |∫ u, (w u - c0) * (f0 u * g0 u) * Real.exp (qdot u.1 V) ∂su2Haar| ≤
        ((1 - m) / (2 * Zδ)) * ∫ u, |f0 u| * |g0 u| * Real.exp (qdot u.1 V) ∂su2Haar := by
      calc |∫ u, (w u - c0) * (f0 u * g0 u) * Real.exp (qdot u.1 V) ∂su2Haar|
          ≤ ∫ u, |(w u - c0) * (f0 u * g0 u) * Real.exp (qdot u.1 V)| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ u, ((1 - m) / (2 * Zδ)) * (|f0 u| * |g0 u| * Real.exp (qdot u.1 V)) ∂su2Haar :=
            integral_mono
              ((((hw_cont.sub continuous_const).mul (hf0_cont.mul hg0_cont)).mul (continuous_qdot_su2_sf V).rexp).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul ((hf0_cont.abs.mul hg0_cont.abs).mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun u => by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                have hm := mul_le_mul_of_nonneg_right (hbound_u u) (Real.exp_pos (qdot u.1 V)).le
                linarith [show (1 - m) / (2 * Zδ) * (|f0 u| * |g0 u|) * Real.exp (qdot u.1 V) =
                  (1 - m) / (2 * Zδ) * (|f0 u| * |g0 u| * Real.exp (qdot u.1 V)) by ring]
        _ = ((1 - m) / (2 * Zδ)) * ∫ u, |f0 u| * |g0 u| * Real.exp (qdot u.1 V) ∂su2Haar :=
            MeasureTheory.integral_const_mul _ _
    have hdiv := div_le_div_of_nonneg_right hint_le hZV.le
    rw [mul_div_assoc] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left habs_fg (div_nonneg (by linarith) (by positivity)))
  -- Bhatia–Davis variance bound for w: Var_V(w) ≤ (1/Zδ - 1) * (1 - m/Zδ)
  have hvar_w : su2Var V w ≤ (1 / Zδ - 1) * (1 - m / Zδ) := by
    have hnn : 0 ≤ su2Expect V (fun u => (1 / Zδ - w u) * (w u - m / Zδ)) :=
      div_nonneg (integral_nonneg fun u => mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hw_hi u)) (sub_nonneg.mpr (hw_lo u))) (Real.exp_pos _).le) hZV.le
    have hpt : (fun u : SU2 => (1 / Zδ - w u) * (w u - m / Zδ)) =
        fun u => (1 / Zδ - 1) * (1 - m / Zδ) * (1 : ℝ) +
          1 * ((1 / Zδ + m / Zδ - 2) * (w u - 1) + (-1) * (w u - 1) ^ 2) := funext fun u => by ring
    have h0 := hsu2_lin ((1 / Zδ - 1) * (1 - m / Zδ)) 1 (fun _ => 1)
      (fun u => (1 / Zδ + m / Zδ - 2) * (w u - 1) + (-1) * (w u - 1) ^ 2) continuous_const
      ((continuous_const.mul (hw_cont.sub continuous_const)).add (continuous_const.mul ((hw_cont.sub continuous_const).pow 2)))
    have hlin2 := hsu2_lin (1 / Zδ + m / Zδ - 2) (-1) (fun u => w u - 1) (fun u => (w u - 1) ^ 2)
        (hw_cont.sub continuous_const) ((hw_cont.sub continuous_const).pow 2)
    rw [hpt, h0, hlin2] at hnn
    have h1 : su2Expect V (fun _ => (1 : ℝ)) = 1 := by unfold su2Expect; simp only [one_mul]; exact div_self hZV.ne'
    have hw1 : su2Expect V (fun u => w u - 1) = 0 := by
      have := hsu2_lin 1 (-1) w (fun _ => 1) hw_cont continuous_const
      have heq : (fun u => 1 * w u + -1 * (1 : ℝ)) = fun u => w u - 1 := funext fun u => by ring
      rw [heq, hw_mean, h1] at this; linarith
    have hvw : su2Expect V (fun u => (w u - 1) ^ 2) = su2Var V w := by unfold su2Var; rw [hw_mean]
    rw [h1, hw1, hvw] at hnn; linarith
  have hdf_sq : df ^ 2 ≤ su2Var V w * su2Var V f := by
    have heq : df = su2Expect V (fun u => (w u - 1) * f0 u) := by
      have := hsu2_lin 1 (-1) (fun u => w u * f0 u) f0 (hw_cont.mul hf0_cont) hf0_cont
      have hpt : (fun u => 1 * (w u * f0 u) + -1 * f0 u) = fun u => (w u - 1) * f0 u := funext fun u => by ring
      rw [hpt, hf0_mean] at this; dsimp only [df]; linarith
    rw [heq]
    have hcs := su2Expect_cs_le V (A := fun u => w u - 1) (B := f0) (hw_cont.sub continuous_const) hf0_cont
    unfold su2Var; rwa [hw_mean]
  have hdg_sq : dg ^ 2 ≤ su2Var V w * su2Var V g := by
    have heq : dg = su2Expect V (fun u => (w u - 1) * g0 u) := by
      have := hsu2_lin 1 (-1) (fun u => w u * g0 u) g0 (hw_cont.mul hg0_cont) hg0_cont
      have hpt : (fun u => 1 * (w u * g0 u) + -1 * g0 u) = fun u => (w u - 1) * g0 u := funext fun u => by ring
      rw [hpt, hg0_mean] at this; dsimp only [dg]; linarith
    rw [heq]
    have hcs := su2Expect_cs_le V (A := fun u => w u - 1) (B := g0) (hw_cont.sub continuous_const) hg0_cont
    unfold su2Var; rwa [hw_mean]
  have hprod_bd : |df * dg| ≤ (1 / Zδ - 1) * (1 - m / Zδ) * B_max := by
    have hvw_nn : 0 ≤ su2Var V w :=
      div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZV.le
    have hvf_nn : 0 ≤ su2Var V f :=
      div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZV.le
    have hvg_nn : 0 ≤ su2Var V g :=
      div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZV.le
    have hsq : |df * dg| ^ 2 ≤ (su2Var V w * Real.sqrt (su2Var V f * su2Var V g)) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hvf_nn hvg_nn)]
      have hmul := mul_le_mul hdf_sq hdg_sq (sq_nonneg dg) (mul_nonneg hvw_nn hvf_nn)
      linarith [show su2Var V w * su2Var V f * (su2Var V w * su2Var V g) =
        su2Var V w ^ 2 * (su2Var V f * su2Var V g) by ring]
    have h1 : |df * dg| ≤ su2Var V w * Real.sqrt (su2Var V f * su2Var V g) := by
      nlinarith [abs_nonneg (df * dg), mul_nonneg hvw_nn (Real.sqrt_nonneg (su2Var V f * su2Var V g))]
    have hB_nn : 0 ≤ B_max := (Real.sqrt_nonneg _).trans hB
    calc |df * dg| ≤ su2Var V w * Real.sqrt (su2Var V f * su2Var V g) := h1
      _ ≤ su2Var V w * B_max := mul_le_mul_of_nonneg_left hB hvw_nn
      _ ≤ (1 / Zδ - 1) * (1 - m / Zδ) * B_max := mul_le_mul_of_nonneg_right hvar_w hB_nn
  -- Maximize quadratic in t = 1 / Zδ ∈ [1, 1 / m] at t = 1 / m = exp E!
  set t : ℝ := 1 / Zδ
  have ht_ge1 : 1 ≤ t := (one_le_div hZδ_pos).mpr hZδ_le
  have ht_le : t ≤ 1 / m := one_div_le_one_div_of_le hm_pos hZδ_ge
  have hbound_t : |su2TiltedExpect Φ (fun u => (f u - su2TiltedExpect Φ f) * (g u - su2TiltedExpect Φ g))| ≤
      ((1 + m) / 2) * t * A_max + (((1 - m) / 2) * t + (t - 1) * (1 - m * t)) * B_max := by
    rw [hcov_id, hshift]
    have htri1 : |c0 * su2Expect V (fun u => f0 u * g0 u) +
        su2Expect V (fun u => (w u - c0) * (f0 u * g0 u)) - df * dg| ≤
        |c0 * su2Expect V (fun u => f0 u * g0 u)| +
        |su2Expect V (fun u => (w u - c0) * (f0 u * g0 u))| + |df * dg| := by
      have ha := abs_sub (c0 * su2Expect V (fun u => f0 u * g0 u) +
        su2Expect V (fun u => (w u - c0) * (f0 u * g0 u))) (df * dg)
      have hb := abs_add_le (c0 * su2Expect V (fun u => f0 u * g0 u))
        (su2Expect V (fun u => (w u - c0) * (f0 u * g0 u)))
      linarith
    have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; positivity
    have hterm1 : |c0 * su2Expect V (fun u => f0 u * g0 u)| ≤ ((1 + m) / 2) * t * A_max := by
      rw [abs_mul, abs_of_nonneg hc0_nn]
      have hc0_eq : c0 = ((1 + m) / 2) * t := by dsimp only [c0, t]; ring
      rw [hc0_eq]; exact mul_le_mul_of_nonneg_left hA (by positivity)
    have hrem_eq : ((1 - m) / (2 * Zδ)) * B_max = ((1 - m) / 2) * t * B_max := by dsimp only [t]; ring
    have hprod_eq : (1 / Zδ - 1) * (1 - m / Zδ) * B_max = (t - 1) * (1 - m * t) * B_max := by dsimp only [t]; ring
    linarith [htri1, hterm1, hrem_bd, hprod_bd, hrem_eq, hprod_eq]
  have hinv_m : 1 / m = Real.exp E := by
    dsimp only [m]; rw [Real.exp_neg, one_div, inv_inv]
  have hdiff : (((Real.exp E + 1) / 2) * A_max + ((Real.exp E - 1) / 2) * B_max) -
      (((1 + m) / 2) * t * A_max + (((1 - m) / 2) * t + (t - 1) * (1 - m * t)) * B_max) =
      (1 / m - t) * (((1 + m) / 2) * A_max + ((1 - m) / 2 - m * (t - 1)) * B_max) := by
    rw [← hinv_m]; field_simp [hm_pos.ne']; ring
  have hmt_le : m * (t - 1) ≤ 1 - m := by
    have h1 : m * t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht_le hm_pos.le
      rwa [mul_one_div_cancel hm_pos.ne'] at this
    linarith
  have hB_nn : 0 ≤ B_max := (Real.sqrt_nonneg _).trans hB
  have hfac_nn : 0 ≤ ((1 + m) / 2) * A_max + ((1 - m) / 2 - m * (t - 1)) * B_max := by
    nlinarith [hAB, hmt_le, hB_nn]
  have hdiff_nn : 0 ≤ (1 / m - t) * (((1 + m) / 2) * A_max + ((1 - m) / 2 - m * (t - 1)) * B_max) :=
    mul_nonneg (sub_nonneg.mpr ht_le) hfac_nn
  linarith

/-- Axis-aligned `SU(2)` covariance diagonalization: for ANY `κ ≥ 0` and `W, D : Fin 4 → ℝ`,
`Cov_{κ e₀}(qdot · W, qdot · D) = λ_∥(κ) * W 0 * D 0 + λ_⊥(κ) * (W 1 * D 1 + W 2 * D 2 + W 3 * D 3)`
with `λ_∥(0) = λ_⊥(0) = 1/4`, and for `κ > 0`, `λ_∥(κ) = 1 - 3 * su2CPerp κ - su2MeanCos κ ^ 2`,
`λ_⊥(κ) = su2CPerp κ`! -/
private lemma su2_cov_qdot_axis_diag {κ : ℝ} (hκ : 0 ≤ κ) (W D : Fin 4 → ℝ) :
    su2Expect (fun k => κ * e0Vec k)
      (fun u => (qdot u.1 W - su2Expect (fun k => κ * e0Vec k) (fun v => qdot v.1 W)) *
                (qdot u.1 D - su2Expect (fun k => κ * e0Vec k) (fun v => qdot v.1 D))) =
      (if κ = 0 then (1 / 4 : ℝ) else 1 - 3 * su2CPerp κ - su2MeanCos κ ^ 2) * (W 0 * D 0) +
      (if κ = 0 then (1 / 4 : ℝ) else su2CPerp κ) * (W 1 * D 1 + W 2 * D 2 + W 3 * D 3) := by
  set V : Fin 4 → ℝ := fun k => κ * e0Vec k
  have hZ_pos : 0 < su2Z V := su2Z_pos_local V
  have hdot : ∀ θ φ ψ, qdot (su2Sph θ φ ψ).1 V = κ * Real.cos θ := fun θ φ ψ => by
    unfold V qdot su2Sph e0Vec; simp; ring
  have hint_cos_2pi : ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
  have hint_sin_2pi : ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin ψ = 0 := by
    rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]
  have hint_cs_2pi : ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ * Real.sin ψ = 0 := by
    have hd : ∀ ψ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun x => (1 / 2 : ℝ) * Real.sin x ^ 2)
        (Real.cos ψ * Real.sin ψ) ψ := fun ψ _ => by
      convert ((Real.hasDerivAt_sin ψ).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
    simp [Real.sin_two_pi, Real.sin_zero]
  have hint_cos2_2pi : ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ψ ^ 2 = Real.pi := by
    have hpt : (fun ψ : ℝ => Real.cos ψ ^ 2) = fun ψ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * ψ) := by
      funext ψ; linarith [Real.cos_two_mul ψ, Real.sin_sq_add_cos_sq ψ]
    rw [hpt, intI_add_sf (f := fun _ => (1 / 2 : ℝ)) (g := fun ψ => (1 / 2 : ℝ) * Real.cos (2 * ψ))
      ((by fun_prop : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun ψ : ℝ => (1 / 2 : ℝ) * Real.cos (2 * ψ))).intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) * Real.cos (2 * ψ) = 0 := by
      have hd : ∀ ψ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun x => (1 / 4 : ℝ) * Real.sin (2 * x))
          ((1 / 2 : ℝ) * Real.cos (2 * ψ)) ψ := fun ψ _ => by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 ψ := by simpa using (hasDerivAt_id ψ).const_mul 2
        convert ((Real.hasDerivAt_sin (2 * ψ)).comp ψ h1).const_mul (1 / 4 : ℝ) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun ψ : ℝ => (1 / 2 : ℝ) * Real.cos (2 * ψ))).intervalIntegrable _ _)]
      rw [show 2 * (2 * Real.pi) = 2 * (2 * Real.pi) by rfl, show 2 * (0 : ℝ) = 0 by norm_num]
      simp [Real.sin_nat_mul_two_pi 2]
    rw [h2]; ring
  have hint_sin2_2pi : ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin ψ ^ 2 = Real.pi := by
    have hpt : (fun ψ : ℝ => Real.sin ψ ^ 2) = fun ψ => 1 - Real.cos ψ ^ 2 := by
      funext ψ; linarith [Real.sin_sq_add_cos_sq ψ]
    rw [hpt, intI_sub_sf (f := fun _ => (1 : ℝ)) (g := fun ψ => Real.cos ψ ^ 2)
      ((by fun_prop : Continuous (fun _ : ℝ => (1 : ℝ))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun ψ : ℝ => Real.cos ψ ^ 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint_cos2_2pi]; ring
  have hint_sc_pi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * Real.cos φ = 0 := by
    have hd : ∀ φ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => (1 / 2 : ℝ) * Real.sin x ^ 2)
        (Real.sin φ * Real.cos φ) φ := fun φ _ => by
      convert ((Real.hasDerivAt_sin φ).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
    simp [Real.sin_pi, Real.sin_zero]
  have hint_sc2_pi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * Real.cos φ ^ 2 = 2 / 3 := by
    have hd : ∀ φ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => -(1 / 3 : ℝ) * Real.cos x ^ 3)
        (Real.sin φ * Real.cos φ ^ 2) φ := fun φ _ => by
      convert ((Real.hasDerivAt_cos φ).pow 3).const_mul (-(1 / 3 : ℝ)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _)]
    rw [Real.cos_pi, Real.cos_zero]; norm_num
  have hint_s3_pi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 3 = 4 / 3 := by
    have hpt : (fun φ : ℝ => Real.sin φ ^ 3) = fun φ => Real.sin φ - Real.sin φ * Real.cos φ ^ 2 := by
      funext φ; linear_combination Real.sin φ * Real.sin_sq_add_cos_sq φ
    rw [hpt, intI_sub_sf (f := Real.sin) (g := fun φ => Real.sin φ * Real.cos φ ^ 2)
      (Real.continuous_sin.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun φ : ℝ => Real.sin φ * Real.cos φ ^ 2)).intervalIntegrable _ _),
      integral_sin, Real.cos_pi, Real.cos_zero, hint_sc2_pi]; norm_num
  -- Zero means for coordinates 1, 2, 3
  have hmean_i : ∀ i : Fin 4, i ≠ 0 → su2Expect V (fun u => u.1 i) = 0 := by
    intro i hi
    unfold su2Expect; rw [div_eq_zero_iff]; left
    rw [su2Haar_sph_eq (F := fun u : SU2 => u.1 i * Real.exp (qdot u.1 V))
      ((continuous_su2_coord_sf i).mul (continuous_qdot_su2_sf V).rexp)]
    unfold sphInt; dsimp only; simp_rw [hdot]
    fin_cases i
    · exact absurd rfl hi
    · have hpt : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (su2Sph θ φ ψ).1 1 * Real.exp (κ * Real.cos θ)) = 0 := fun θ => by
        simp only [su2Sph, Matrix.cons_val_one, Matrix.cons_val_zero, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        rw [show (fun φ => Real.sin φ * (2 * Real.pi * (Real.sin θ * Real.cos φ * Real.exp (κ * Real.cos θ)))) =
              fun φ => (2 * Real.pi * Real.sin θ * Real.exp (κ * Real.cos θ)) * (Real.sin φ * Real.cos φ) by
          funext φ; ring, intervalIntegral.integral_const_mul, hint_sc_pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (su2Sph θ φ ψ).1 2 * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        simp only [su2Sph, Matrix.cons_val]
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.cos ψ * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.cos ψ by
          funext ψ; ring, intervalIntegral.integral_const_mul, hint_cos_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (su2Sph θ φ ψ).1 3 * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        simp only [su2Sph, Matrix.cons_val]
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.sin ψ * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.sin ψ by
          funext ψ; ring, intervalIntegral.integral_const_mul, hint_sin_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
  -- Off-diagonal second moments vanish
  have hoff : ∀ i j : Fin 4, i ≠ j → su2Expect V (fun u => u.1 i * u.1 j) = 0 := by
    intro i j hij
    unfold su2Expect; rw [div_eq_zero_iff]; left
    rw [su2Haar_sph_eq (F := fun u : SU2 => u.1 i * u.1 j * Real.exp (qdot u.1 V))
      (((continuous_su2_coord_sf i).mul (continuous_su2_coord_sf j)).mul (continuous_qdot_su2_sf V).rexp)]
    unfold sphInt; dsimp only; simp_rw [hdot]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp only [su2Sph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · -- (0, 1)
      have hpt : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ => by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [show (fun φ => Real.sin φ * (2 * Real.pi * (Real.cos θ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)))) =
              fun φ => (2 * Real.pi * Real.cos θ * Real.sin θ * Real.exp (κ * Real.cos θ)) * (Real.sin φ * Real.cos φ) by
          funext φ; ring, intervalIntegral.integral_const_mul, hint_sc_pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (0, 2)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.cos θ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.cos θ * Real.sin θ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.cos ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_cos_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (0, 3)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.cos θ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.cos θ * Real.sin θ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.sin ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_sin_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (1, 0)
      have hpt : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos φ * Real.cos θ * Real.exp (κ * Real.cos θ)) = 0 := fun θ => by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [show (fun φ => Real.sin φ * (2 * Real.pi * (Real.sin θ * Real.cos φ * Real.cos θ * Real.exp (κ * Real.cos θ)))) =
              fun φ => (2 * Real.pi * Real.cos θ * Real.sin θ * Real.exp (κ * Real.cos θ)) * (Real.sin φ * Real.cos φ) by
          funext φ; ring, intervalIntegral.integral_const_mul, hint_sc_pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (1, 2)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ ^ 2 * Real.cos φ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.cos ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_cos_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (1, 3)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ ^ 2 * Real.cos φ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.sin ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_sin_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (2, 0)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.cos ψ * Real.cos θ * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.cos ψ * Real.cos θ * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.cos θ * Real.sin θ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.cos ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_cos_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (2, 1)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.cos ψ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.cos ψ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ ^ 2 * Real.cos φ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.cos ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_cos_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (2, 3)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.cos ψ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.cos ψ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)) * (Real.cos ψ * Real.sin ψ) by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_cs_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (3, 0)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.sin ψ * Real.cos θ * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.sin ψ * Real.cos θ * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.cos θ * Real.sin θ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.sin ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_sin_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (3, 1)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.sin ψ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.sin ψ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ ^ 2 * Real.cos φ * Real.sin φ * Real.exp (κ * Real.cos θ)) * Real.sin ψ by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_sin_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
    · -- (3, 2)
      have hpt : ∀ θ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.sin ψ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) = 0 := fun θ φ => by
        rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.sin ψ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) =
              fun ψ => (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)) * (Real.cos ψ * Real.sin ψ) by funext ψ; ring,
          intervalIntegral.integral_const_mul, hint_cs_2pi, mul_zero]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
  -- Transverse diagonal second moments `su2Expect V (u_i^2)` for i = 1, 2, 3
  have hperp_num : ∀ i : Fin 4, i ≠ 0 →
      (∫ u : SU2, u.1 i * u.1 i * Real.exp (qdot u.1 V) ∂su2Haar) =
        (2 / (3 * Real.pi)) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
    intro i hi
    have hsub : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 4 * Real.exp (κ * Real.cos θ)) =
        ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
      have hcomp := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := Real.pi)
        (g := fun x : ℝ => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))
        (f := Real.cos) (f' := fun θ => -Real.sin θ)
        (fun θ _ => Real.hasDerivAt_cos θ)
        (by fun_prop : Continuous (fun θ => -Real.sin θ)).continuousOn
        (by fun_prop)
      simp only [Function.comp_def, Real.cos_zero, Real.cos_pi] at hcomp
      rw [intervalIntegral.integral_symm (-1) 1] at hcomp
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
          (1 - Real.cos θ ^ 2) * Real.sqrt (1 - Real.cos θ ^ 2) * Real.exp (κ * Real.cos θ) * -Real.sin θ) =
          -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 4 * Real.exp (κ * Real.cos θ)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
        have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, Real.sqrt_sq hsin_nn]; ring
      rw [hcongr] at hcomp; linarith
    rw [su2Haar_sph_eq (F := fun u : SU2 => u.1 i * u.1 i * Real.exp (qdot u.1 V))
      (((continuous_su2_coord_sf i).mul (continuous_su2_coord_sf i)).mul (continuous_qdot_su2_sf V).rexp)]
    unfold sphInt; dsimp only; simp_rw [hdot]
    rw [← hsub]
    fin_cases i
    · exact absurd rfl hi
    · simp only [su2Sph, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hpt : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)) =
          (4 * Real.pi / 3) * (Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) := fun θ => by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [show (fun φ => Real.sin φ * (2 * Real.pi * (Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) * Real.exp (κ * Real.cos θ)))) =
              fun φ => (2 * Real.pi * Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) * (Real.sin φ * Real.cos φ ^ 2) by
          funext φ; ring, intervalIntegral.integral_const_mul, hint_sc2_pi]; ring
      simp_rw [hpt]
      rw [show (fun θ => Real.sin θ ^ 2 * ((4 * Real.pi / 3) * (Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)))) =
            fun θ => (4 * Real.pi / 3) * (Real.sin θ ^ 4 * Real.exp (κ * Real.cos θ)) by funext θ; ring,
        intervalIntegral.integral_const_mul]; field_simp [Real.pi_ne_zero]; ring
    · simp only [su2Sph, Matrix.cons_val]
      have hpt : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.cos ψ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) =
          (4 * Real.pi / 3) * (Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) := fun θ => by
        have hψ : ∀ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.sin φ * Real.cos ψ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) =
            Real.pi * (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)) := fun φ => by
          rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.cos ψ * (Real.sin θ * Real.sin φ * Real.cos ψ) * Real.exp (κ * Real.cos θ)) =
                fun ψ => (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)) * Real.cos ψ ^ 2 by funext ψ; ring,
            intervalIntegral.integral_const_mul, hint_cos2_2pi]; ring
        simp_rw [hψ]
        rw [show (fun φ => Real.sin φ * (Real.pi * (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)))) =
              fun φ => (Real.pi * Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) * Real.sin φ ^ 3 by funext φ; ring,
          intervalIntegral.integral_const_mul, hint_s3_pi]; ring
      simp_rw [hpt]
      rw [show (fun θ => Real.sin θ ^ 2 * ((4 * Real.pi / 3) * (Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)))) =
            fun θ => (4 * Real.pi / 3) * (Real.sin θ ^ 4 * Real.exp (κ * Real.cos θ)) by funext θ; ring,
        intervalIntegral.integral_const_mul]; field_simp [Real.pi_ne_zero]; ring
    · simp only [su2Sph, Matrix.cons_val]
      have hpt : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, Real.sin φ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.sin φ * Real.sin ψ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) =
          (4 * Real.pi / 3) * (Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) := fun θ => by
        have hψ : ∀ φ, (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.sin φ * Real.sin ψ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) =
            Real.pi * (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)) := fun φ => by
          rw [show (fun ψ => Real.sin θ * Real.sin φ * Real.sin ψ * (Real.sin θ * Real.sin φ * Real.sin ψ) * Real.exp (κ * Real.cos θ)) =
                fun ψ => (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)) * Real.sin ψ ^ 2 by funext ψ; ring,
            intervalIntegral.integral_const_mul, hint_sin2_2pi]; ring
        simp_rw [hψ]
        rw [show (fun φ => Real.sin φ * (Real.pi * (Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.exp (κ * Real.cos θ)))) =
              fun φ => (Real.pi * Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)) * Real.sin φ ^ 3 by funext φ; ring,
          intervalIntegral.integral_const_mul, hint_s3_pi]; ring
      simp_rw [hpt]
      rw [show (fun θ => Real.sin θ ^ 2 * ((4 * Real.pi / 3) * (Real.sin θ ^ 2 * Real.exp (κ * Real.cos θ)))) =
            fun θ => (4 * Real.pi / 3) * (Real.sin θ ^ 4 * Real.exp (κ * Real.cos θ)) by funext θ; ring,
        intervalIntegral.integral_const_mul]; field_simp [Real.pi_ne_zero]; ring
  -- Evaluate `su2Expect V (u_i^2)` for i = 1, 2, 3 and `su2Var V (u_0)`
  have hdiag_perp : ∀ i : Fin 4, i ≠ 0 →
      su2Expect V (fun u => u.1 i * u.1 i) = if κ = 0 then (1 / 4 : ℝ) else su2CPerp κ := by
    intro i hi
    unfold su2Expect; rw [hperp_num i hi, su2Z_e0_eq_su2Z1 κ]
    by_cases hκ0 : κ = 0
    · subst hκ0; simp only [↓reduceIte, zero_mul, Real.exp_zero, mul_one]
      have hZ0 : su2Z1 0 = Real.pi / 2 := by
        unfold su2Z1
        have hcomp := intervalIntegral.integral_comp_mul_deriv
          (a := (0 : ℝ)) (b := Real.pi) (g := fun x => Real.sqrt (1 - x ^ 2) * 1)
          (f := Real.cos) (f' := fun θ => -Real.sin θ)
          (fun θ _ => Real.hasDerivAt_cos θ)
          (by fun_prop : Continuous (fun θ => -Real.sin θ)).continuousOn (by fun_prop)
        simp only [Function.comp_def, Real.cos_zero, Real.cos_pi, mul_one] at hcomp
        rw [intervalIntegral.integral_symm (-1) 1] at hcomp
        have hcongr : (∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (1 - Real.cos θ ^ 2) * -Real.sin θ) =
            -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2) := by
          rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun θ hθ => ?_
          rw [uIcc_of_le Real.pi_pos.le] at hθ
          rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
            Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]; ring
        have hs2 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
          have hpt : (fun θ => Real.sin θ ^ 2) = fun θ => (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * θ) := by
            funext θ; linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
          rw [hpt, intI_sub_sf (f := fun _ => (1 / 2 : ℝ)) (g := fun θ => (1 / 2 : ℝ) * Real.cos (2 * θ))
            ((by fun_prop : Continuous (fun _ : ℝ => (1 / 2 : ℝ))).intervalIntegrable _ _)
            ((by fun_prop : Continuous (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (2 * θ))).intervalIntegrable _ _),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          have h0 : ∫ θ in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * Real.cos (2 * θ) = 0 := by
            have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => (1 / 4 : ℝ) * Real.sin (2 * x))
                ((1 / 2 : ℝ) * Real.cos (2 * θ)) θ := fun θ _ => by
              have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
              convert ((Real.hasDerivAt_sin (2 * θ)).comp θ h1).const_mul (1 / 4 : ℝ) using 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
            simp [Real.sin_two_pi, Real.sin_zero]
          rw [h0]; ring
        simp only [zero_mul, Real.exp_zero, mul_one]; linarith
      have hI4 : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) = 3 * Real.pi / 8 := by
        have hcomp := intervalIntegral.integral_comp_mul_deriv
          (a := (0 : ℝ)) (b := Real.pi) (g := fun x => (1 - x ^ 2) * Real.sqrt (1 - x ^ 2))
          (f := Real.cos) (f' := fun θ => -Real.sin θ)
          (fun θ _ => Real.hasDerivAt_cos θ)
          (by fun_prop : Continuous (fun θ => -Real.sin θ)).continuousOn (by fun_prop)
        simp only [Function.comp_def, Real.cos_zero, Real.cos_pi] at hcomp
        rw [intervalIntegral.integral_symm (-1) 1] at hcomp
        have hcongr : (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) * Real.sqrt (1 - Real.cos θ ^ 2) * -Real.sin θ) =
            -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 4) := by
          rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun θ hθ => ?_
          rw [uIcc_of_le Real.pi_pos.le] at hθ
          rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
            Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]; ring
        have hs4 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 4 = 3 * Real.pi / 8 := by
          have hpt : (fun θ => Real.sin θ ^ 4) =
              fun θ => (3 / 8 : ℝ) + (-(1 / 2 : ℝ) * Real.cos (2 * θ) + (1 / 8 : ℝ) * Real.cos (4 * θ)) := by
            funext θ
            have h2 := Real.cos_two_mul θ
            have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
              rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
            nlinarith [Real.sin_sq_add_cos_sq θ]
          rw [hpt, intI_add_sf (f := fun _ => (3 / 8 : ℝ))
              (g := fun θ => -(1 / 2 : ℝ) * Real.cos (2 * θ) + (1 / 8 : ℝ) * Real.cos (4 * θ))
              ((by fun_prop : Continuous (fun _ : ℝ => (3 / 8 : ℝ))).intervalIntegrable _ _)
              ((by fun_prop : Continuous (fun θ : ℝ => -(1 / 2 : ℝ) * Real.cos (2 * θ) + (1 / 8 : ℝ) * Real.cos (4 * θ))).intervalIntegrable _ _),
            intI_add_sf (f := fun θ => -(1 / 2 : ℝ) * Real.cos (2 * θ)) (g := fun θ => (1 / 8 : ℝ) * Real.cos (4 * θ))
              ((by fun_prop : Continuous (fun θ : ℝ => -(1 / 2 : ℝ) * Real.cos (2 * θ))).intervalIntegrable _ _)
              ((by fun_prop : Continuous (fun θ : ℝ => (1 / 8 : ℝ) * Real.cos (4 * θ))).intervalIntegrable _ _),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          have h20 : ∫ θ in (0 : ℝ)..Real.pi, -(1 / 2 : ℝ) * Real.cos (2 * θ) = 0 := by
            have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => -(1 / 4 : ℝ) * Real.sin (2 * x))
                (-(1 / 2 : ℝ) * Real.cos (2 * θ)) θ := fun θ _ => by
              have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
              convert ((Real.hasDerivAt_sin (2 * θ)).comp θ h1).const_mul (-(1 / 4 : ℝ)) using 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
            simp [Real.sin_two_pi, Real.sin_zero]
          have h40 : ∫ θ in (0 : ℝ)..Real.pi, (1 / 8 : ℝ) * Real.cos (4 * θ) = 0 := by
            have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => (1 / 32 : ℝ) * Real.sin (4 * x))
                ((1 / 8 : ℝ) * Real.cos (4 * θ)) θ := fun θ _ => by
              have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 θ := by simpa using (hasDerivAt_id θ).const_mul 4
              convert ((Real.hasDerivAt_sin (4 * θ)).comp θ h1).const_mul (1 / 32 : ℝ) using 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
            have hs4p : Real.sin (4 * Real.pi) = 0 := by
              rw [show 4 * Real.pi = ((2 : ℕ) : ℝ) * (2 * Real.pi) by norm_num; ring]; exact Real.sin_nat_mul_two_pi 2
            simp [hs4p, Real.sin_zero]
          rw [h20, h40]; ring
        linarith
      rw [hZ0, hI4]; field_simp [Real.pi_ne_zero]; ring
    · simp only [hκ0, ↓reduceIte]
      unfold su2CPerp
      set J := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)
      field_simp [Real.pi_ne_zero, (su2Z1_pos κ).ne']
  have hmean0' : su2Expect V (fun u => u.1 0) = if κ = 0 then 0 else su2MeanCos κ := by
    have heq : su2Expect V (fun u => u.1 0) = su2MeanCos κ := su2Mean_eq_su2MeanCos κ
    rw [heq]
    by_cases hκ0 : κ = 0
    · subst hκ0; simp only [↓reduceIte]; unfold su2MeanCos su2M1
      rw [div_eq_zero_iff]; left
      have hcomp := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := Real.pi) (g := fun x => x * Real.sqrt (1 - x ^ 2) * Real.exp (0 * x))
        (f := Real.cos) (f' := fun θ => -Real.sin θ)
        (fun θ _ => Real.hasDerivAt_cos θ)
        (by fun_prop : Continuous (fun θ => -Real.sin θ)).continuousOn (by fun_prop)
      simp only [Function.comp_def, Real.cos_zero, Real.cos_pi, zero_mul, Real.exp_zero, mul_one] at hcomp
      rw [intervalIntegral.integral_symm (-1) 1] at hcomp
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sqrt (1 - Real.cos θ ^ 2) * -Real.sin θ) =
          -(∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ 2) := by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]; ring
      have h0 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ 2 = 0 := by
        have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun x => (1 / 3 : ℝ) * Real.sin x ^ 3)
            (Real.cos θ * Real.sin θ ^ 2) θ := fun θ _ => by
          convert ((Real.hasDerivAt_sin θ).pow 3).const_mul (1 / 3 : ℝ) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_cos.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _)]
        simp [Real.sin_pi, Real.sin_zero]
      simp only [zero_mul, Real.exp_zero, mul_one]; linarith
    · simp [hκ0]
  -- Expand covariance using `u_0^2 + u_1^2 + u_2^2 + u_3^2 = 1`
  have hsu2_lin : ∀ (a b : ℝ) (h1 h2 : SU2 → ℝ), Continuous h1 → Continuous h2 →
      su2Expect V (fun u => a * h1 u + b * h2 u) = a * su2Expect V h1 + b * su2Expect V h2 := by
    intro a b h1 h2 hc1 hc2
    unfold su2Expect
    have hpt : (fun u : SU2 => (a * h1 u + b * h2 u) * Real.exp (qdot u.1 V)) =
        fun u => a * (h1 u * Real.exp (qdot u.1 V)) + b * (h2 u * Real.exp (qdot u.1 V)) := funext fun u => by ring
    have hi1 : Integrable (fun u : SU2 => a * (h1 u * Real.exp (qdot u.1 V))) su2Haar :=
      (continuous_const.mul (hc1.mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SU2 => b * (h2 u * Real.exp (qdot u.1 V))) su2Haar :=
      (continuous_const.mul (hc2.mul (continuous_qdot_su2_sf V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, int_add_sf hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
  have h1_mean : su2Expect V (fun _ => (1 : ℝ)) = 1 := by
    unfold su2Expect; simp only [one_mul]; exact div_self hZ_pos.ne'
  have h00 : su2Expect V (fun u => u.1 0 * u.1 0) =
      1 - 3 * (if κ = 0 then (1 / 4 : ℝ) else su2CPerp κ) := by
    have hsum1 : (fun u : SU2 => u.1 0 * u.1 0) =
        fun u => 1 * (1 : ℝ) + (-1) * (u.1 1 * u.1 1 + (u.1 2 * u.1 2 + u.1 3 * u.1 3)) := funext fun u => by
      have hu := u.2; linarith
    have hlin0 := hsu2_lin 1 (-1) (fun _ => 1)
      (fun u => u.1 1 * u.1 1 + (u.1 2 * u.1 2 + u.1 3 * u.1 3)) continuous_const
      (((continuous_su2_coord_sf 1).mul (continuous_su2_coord_sf 1)).add
        (((continuous_su2_coord_sf 2).mul (continuous_su2_coord_sf 2)).add
          ((continuous_su2_coord_sf 3).mul (continuous_su2_coord_sf 3))))
    rw [hsum1, hlin0]
    have h123 : su2Expect V (fun u => u.1 1 * u.1 1 + (u.1 2 * u.1 2 + u.1 3 * u.1 3)) =
        3 * (if κ = 0 then (1 / 4 : ℝ) else su2CPerp κ) := by
      have ha := hsu2_lin 1 1 (fun u => u.1 1 * u.1 1) (fun u => u.1 2 * u.1 2 + u.1 3 * u.1 3)
        ((continuous_su2_coord_sf 1).mul (continuous_su2_coord_sf 1))
        (((continuous_su2_coord_sf 2).mul (continuous_su2_coord_sf 2)).add
          ((continuous_su2_coord_sf 3).mul (continuous_su2_coord_sf 3)))
      have hb := hsu2_lin 1 1 (fun u => u.1 2 * u.1 2) (fun u => u.1 3 * u.1 3)
        ((continuous_su2_coord_sf 2).mul (continuous_su2_coord_sf 2))
        ((continuous_su2_coord_sf 3).mul (continuous_su2_coord_sf 3))
      simp only [one_mul] at ha hb
      rw [ha, hb, hdiag_perp 1 (by decide), hdiag_perp 2 (by decide), hdiag_perp 3 (by decide)]; ring
    rw [h1_mean, h123]; ring
  -- Evaluate E[qdot u W], E[qdot u D], and E[(qdot u W)(qdot u D)]
  have hsu2_sum : ∀ (f : Fin 4 → SU2 → ℝ), (∀ i, Continuous (f i)) →
      su2Expect V (fun u => ∑ i : Fin 4, f i u) = ∑ i : Fin 4, su2Expect V (f i) := by
    intro f hf
    unfold su2Expect; rw [← Finset.sum_div]; congr 1
    simp_rw [Finset.sum_mul]
    exact integral_finset_sum_dp Finset.univ fun i _ =>
      ((hf i).mul (continuous_qdot_su2_sf V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEW : su2Expect V (fun u => qdot u.1 W) = W 0 * (if κ = 0 then 0 else su2MeanCos κ) := by
    have hpt : (fun u : SU2 => qdot u.1 W) = fun u => ∑ i : Fin 4, W i * u.1 i := funext fun u => by
      unfold qdot; rw [Fin.sum_univ_four]; ring
    have hs := hsu2_sum (fun i u => W i * u.1 i) (fun i => continuous_const.mul (continuous_su2_coord_sf i))
    rw [hpt, hs, Fin.sum_univ_four]
    have hsc : ∀ i : Fin 4, su2Expect V (fun u => W i * u.1 i) = W i * su2Expect V (fun u => u.1 i) := fun i => by
      unfold su2Expect
      rw [show (fun u : SU2 => W i * u.1 i * Real.exp (qdot u.1 V)) =
            fun u => W i * (u.1 i * Real.exp (qdot u.1 V)) by funext u; ring,
        MeasureTheory.integral_const_mul, mul_div_assoc]
    simp_rw [hsc]
    rw [hmean0', hmean_i 1 (by decide), hmean_i 2 (by decide), hmean_i 3 (by decide)]; ring
  have hED : su2Expect V (fun u => qdot u.1 D) = D 0 * (if κ = 0 then 0 else su2MeanCos κ) := by
    have hpt : (fun u : SU2 => qdot u.1 D) = fun u => ∑ i : Fin 4, D i * u.1 i := funext fun u => by
      unfold qdot; rw [Fin.sum_univ_four]; ring
    have hs := hsu2_sum (fun i u => D i * u.1 i) (fun i => continuous_const.mul (continuous_su2_coord_sf i))
    rw [hpt, hs, Fin.sum_univ_four]
    have hsc : ∀ i : Fin 4, su2Expect V (fun u => D i * u.1 i) = D i * su2Expect V (fun u => u.1 i) := fun i => by
      unfold su2Expect
      rw [show (fun u : SU2 => D i * u.1 i * Real.exp (qdot u.1 V)) =
            fun u => D i * (u.1 i * Real.exp (qdot u.1 V)) by funext u; ring,
        MeasureTheory.integral_const_mul, mul_div_assoc]
    simp_rw [hsc]
    rw [hmean0', hmean_i 1 (by decide), hmean_i 2 (by decide), hmean_i 3 (by decide)]; ring
  have hEWD : su2Expect V (fun u => qdot u.1 W * qdot u.1 D) =
      (1 - 3 * (if κ = 0 then (1 / 4 : ℝ) else su2CPerp κ)) * (W 0 * D 0) +
      (if κ = 0 then (1 / 4 : ℝ) else su2CPerp κ) * (W 1 * D 1 + W 2 * D 2 + W 3 * D 3) := by
    have hpt : (fun u : SU2 => qdot u.1 W * qdot u.1 D) =
        fun u => ∑ i : Fin 4, ∑ j : Fin 4, (W i * D j) * (u.1 i * u.1 j) := funext fun u => by
      unfold qdot; simp only [Fin.sum_univ_four]; ring
    have hs := hsu2_sum (fun i u => ∑ j : Fin 4, (W i * D j) * (u.1 i * u.1 j)) fun i =>
      continuous_finset_sum_dp _ fun j _ =>
        continuous_const.mul ((continuous_su2_coord_sf i).mul (continuous_su2_coord_sf j))
    rw [hpt, hs]
    have hinner : ∀ i : Fin 4,
        su2Expect V (fun u => ∑ j : Fin 4, (W i * D j) * (u.1 i * u.1 j)) =
        ∑ j : Fin 4, (W i * D j) * su2Expect V (fun u => u.1 i * u.1 j) := fun i => by
      have hsj := hsu2_sum (fun j u => (W i * D j) * (u.1 i * u.1 j)) fun j =>
        continuous_const.mul ((continuous_su2_coord_sf i).mul (continuous_su2_coord_sf j))
      rw [hsj]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold su2Expect
      rw [show (fun u : SU2 => (W i * D j) * (u.1 i * u.1 j) * Real.exp (qdot u.1 V)) =
            fun u => (W i * D j) * (u.1 i * u.1 j * Real.exp (qdot u.1 V)) by funext u; ring,
        MeasureTheory.integral_const_mul, mul_div_assoc]
    simp_rw [hinner, Fin.sum_univ_four]
    rw [h00, hdiag_perp 1 (by decide), hdiag_perp 2 (by decide), hdiag_perp 3 (by decide),
      hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 0 3 (by decide),
      hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 1 3 (by decide),
      hoff 2 0 (by decide), hoff 2 1 (by decide), hoff 2 3 (by decide),
      hoff 3 0 (by decide), hoff 3 1 (by decide), hoff 3 2 (by decide)]; ring
  -- Cov(X, Y) = E[XY] - E[X] E[Y]
  set mW := su2Expect V (fun v => qdot v.1 W)
  set mD := su2Expect V (fun v => qdot v.1 D)
  have hcov_exp : su2Expect V (fun u => (qdot u.1 W - mW) * (qdot u.1 D - mD)) =
      su2Expect V (fun u => qdot u.1 W * qdot u.1 D) - mW * mD := by
    have hpt : (fun u : SU2 => (qdot u.1 W - mW) * (qdot u.1 D - mD)) =
        fun u => 1 * (qdot u.1 W * qdot u.1 D) +
          1 * ((-mD) * qdot u.1 W + 1 * ((-mW) * qdot u.1 D + (mW * mD) * (1 : ℝ))) := funext fun u => by ring
    have h0 := hsu2_lin 1 1 (fun u => qdot u.1 W * qdot u.1 D)
      (fun u => (-mD) * qdot u.1 W + 1 * ((-mW) * qdot u.1 D + (mW * mD) * (1 : ℝ)))
      ((continuous_qdot_su2_sf W).mul (continuous_qdot_su2_sf D))
      ((continuous_const.mul (continuous_qdot_su2_sf W)).add
        (continuous_const.mul ((continuous_const.mul (continuous_qdot_su2_sf D)).add continuous_const)))
    have h1 := hsu2_lin (-mD) 1 (fun u => qdot u.1 W)
      (fun u => (-mW) * qdot u.1 D + (mW * mD) * (1 : ℝ)) (continuous_qdot_su2_sf W)
      ((continuous_const.mul (continuous_qdot_su2_sf D)).add continuous_const)
    have h2 := hsu2_lin (-mW) (mW * mD) (fun u => qdot u.1 D) (fun _ => 1)
      (continuous_qdot_su2_sf D) continuous_const
    rw [hpt, h0, h1, h2, h1_mean]
    change 1 * _ + 1 * (-mD * mW + 1 * (-mW * mD + mW * mD * 1)) = _; ring
  change su2Expect V (fun u => (qdot u.1 W - mW) * (qdot u.1 D - mD)) = _
  rw [hcov_exp, hEWD, hEW, hED]
  split_ifs <;> ring

/-- Upper and lower eigenvalue envelopes for the `S³` Boltzmann covariance tensor:
`lMax x = 1 / (1 + √(9 + x²))`, `cMin y = (7 - √(9 + y²)) / (1 + √(9 + y²))²`. -/
def su2LMax (x : ℝ) : ℝ := 1 / (1 + Real.sqrt (9 + x ^ 2))
def su2CMin (y : ℝ) : ℝ := (7 - Real.sqrt (9 + y ^ 2)) / (1 + Real.sqrt (9 + y ^ 2)) ^ 2

/-- Sharp `R`-dependent residual chordal-Lipschitz bound (ZERO singularity at `u + R = 0`!):
for `R, W : Fin 4 → ℝ` with `rR = √(qnormSq R)`, `β > 0`, `β * (rR + 1) ≤ 18 / 5`,
setting `λ_hi = su2LMax (β * max 0 (rR - 1))`, `λ_lo = su2CMin (β * (rR + 1))`,
`λ_mid = (λ_hi + λ_lo) / 2`, `λ_rad = (λ_hi - λ_lo) / 2`, the residual
`r_func u = β * su2Expect (β(u + R)) (qdot · W) - (β² * λ_mid) * qdot u.1 W`
is chordal `(β² * λ_rad * √(qnormSq W))`-Lipschitz on `SU(2)`! -/
private lemma su2_slot_residual_chordal_lip {β : ℝ} (hβ : 0 < β)
    (R W : Fin 4 → ℝ) (hβR : β * (Real.sqrt (qnormSq R) + 1) ≤ 18 / 5) :
    let rR := Real.sqrt (qnormSq R)
    let lamHi := su2LMax (β * max 0 (rR - 1))
    let lamLo := su2CMin (β * (rR + 1))
    let lamMid := (lamHi + lamLo) / 2
    let lamRad := (lamHi - lamLo) / 2
    ∀ u₁ u₂ : SU2,
      |(β * su2Expect (fun j => β * (u₂.1 j + R j)) (fun v => qdot v.1 W) - (β ^ 2 * lamMid) * qdot u₂.1 W) -
       (β * su2Expect (fun j => β * (u₁.1 j + R j)) (fun v => qdot v.1 W) - (β ^ 2 * lamMid) * qdot u₁.1 W)| ≤
        β ^ 2 * lamRad * Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁ := by
  intro rR lamHi lamLo lamMid lamRad u₁ u₂
  let D : Fin 4 → ℝ := u₂.1 - u₁.1
  let us : ℝ → Fin 4 → ℝ := fun s j => u₁.1 j + s * D j
  let Vs : ℝ → Fin 4 → ℝ := fun s j => β * (us s j + R j)
  let Φ : ℝ → ℝ := fun s => β * su2Expect (Vs s) (fun v => qdot v.1 W) - (β ^ 2 * lamMid) * qdot (us s) W
  have hu0 : us 0 = u₁.1 := funext fun j => by dsimp only [us]; ring
  have hu1 : us 1 = u₂.1 := funext fun j => by dsimp only [us, D]; simp only [Pi.sub_apply]; ring
  have hΦ0 : Φ 0 = β * su2Expect (fun j => β * (u₁.1 j + R j)) (fun v => qdot v.1 W) - (β ^ 2 * lamMid) * qdot u₁.1 W := by
    dsimp only [Φ, Vs]; rw [hu0]
  have hΦ1 : Φ 1 = β * su2Expect (fun j => β * (u₂.1 j + R j)) (fun v => qdot v.1 W) - (β ^ 2 * lamMid) * qdot u₂.1 W := by
    dsimp only [Φ, Vs]; rw [hu1]
  -- Derivative of Φ(s)
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
      (β ^ 2 * (su2Expect (Vs s) (fun v => (qdot v.1 W - su2Expect (Vs s) (fun z => qdot z.1 W)) *
        (qdot v.1 D - su2Expect (Vs s) (fun z => qdot z.1 D))) - lamMid * qdot D W)) s := by
    intro s
    have hV_lin : ∀ t j, Vs t j = Vs 0 j + t * (β * D j) := fun t j => by
      dsimp only [Vs, us]; ring
    have hZ_pos : 0 < su2Z (Vs s) := su2Z_pos_local (Vs s)
    set M0 := Real.sqrt (qnormSq (Vs 0))
    set MbD := Real.sqrt (qnormSq (fun j => β * D j))
    have hdot_le : ∀ (v : Fin 4 → ℝ) (u : SU2), |qdot u.1 v| ≤ Real.sqrt (qnormSq v) := fun v u =>
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 v)
    have hdiff_gen : ∀ (g : SU2 → ℝ) (hg : Continuous g),
        HasDerivAt (fun t => ∫ u : SU2, g u * Real.exp (qdot u.1 (Vs t)) ∂su2Haar)
          (∫ u : SU2, g u * (β * qdot u.1 D) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar) s := by
      intro g hg
      obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
      let B : ℝ := |g ug| * MbD * Real.exp (M0 + (|s| + 1) * MbD)
      have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun t u => g u * Real.exp (qdot u.1 (Vs t)))
        (F' := fun t u => g u * qdot u.1 (fun j => β * D j) * Real.exp (qdot u.1 (Vs t)))
        (bound := fun _ => B) (Metric.ball_mem_nhds s one_pos)
        (Eventually.of_forall fun t => (hg.mul (continuous_qdot_su2_sf (Vs t)).rexp).aestronglyMeasurable)
        ((hg.mul (continuous_qdot_su2_sf (Vs s)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hg.mul (continuous_qdot_su2_sf _)).mul (continuous_qdot_su2_sf (Vs s)).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u t ht => by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have ht_le : |t| ≤ |s| + 1 := by linarith [abs_sub_abs_le_abs_sub t s]
          have hVt_le : qdot u.1 (Vs t) ≤ M0 + (|s| + 1) * MbD := by
            have hlin : qdot u.1 (Vs t) = qdot u.1 (Vs 0) + t * qdot u.1 (fun j => β * D j) := by
              unfold qdot; simp_rw [hV_lin t]; ring
            rw [hlin]
            have ha := (le_abs_self _).trans (hdot_le (Vs 0) u)
            have hb : t * qdot u.1 (fun j => β * D j) ≤ (|s| + 1) * MbD := (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul ht_le (hdot_le _ u) (abs_nonneg _) (by positivity))
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (hug (Set.mem_univ u)) (hdot_le _ u) (abs_nonneg _) (abs_nonneg _))
            (Real.exp_le_exp.mpr hVt_le) (Real.exp_pos _).le (by positivity))
        (integrable_const B)
        (Eventually.of_forall fun u t _ => by
          have hlin : ∀ x, qdot u.1 (Vs x) = qdot u.1 (Vs 0) + x * qdot u.1 (fun j => β * D j) := fun x => by
            unfold qdot; simp_rw [hV_lin x]; ring
          have hfn : (fun x => g u * Real.exp (qdot u.1 (Vs x))) =
              fun x => g u * Real.exp (qdot u.1 (Vs 0) + x * qdot u.1 (fun j => β * D j)) :=
            funext fun x => congrArg (fun y => g u * Real.exp y) (hlin x)
          rw [hfn, hlin t]
          have hd : HasDerivAt (fun x => qdot u.1 (Vs 0) + x * qdot u.1 (fun j => β * D j))
              (qdot u.1 (fun j => β * D j)) t := by
            simpa using ((hasDerivAt_id t).mul_const (qdot u.1 (fun j => β * D j))).const_add (qdot u.1 (Vs 0))
          convert (hd.exp).const_mul (g u) using 1; ring)).2
      have hbd_eq : ∀ u : SU2, qdot u.1 (fun j => β * D j) = β * qdot u.1 D := fun u => by unfold qdot; ring
      simpa only [hbd_eq] using h1
    have hnum_d := hdiff_gen (fun u => qdot u.1 W) (continuous_qdot_su2_sf W)
    have hden_d : HasDerivAt (fun t => su2Z (Vs t))
        (∫ u : SU2, (β * qdot u.1 D) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar) s := by
      simpa [su2Z] using hdiff_gen (fun _ => 1) continuous_const
    have hE_d : HasDerivAt (fun t => su2Expect (Vs t) (fun u => qdot u.1 W))
        (β * su2Expect (Vs s) (fun u => (qdot u.1 W - su2Expect (Vs s) (fun z => qdot z.1 W)) *
          (qdot u.1 D - su2Expect (Vs s) (fun z => qdot z.1 D)))) s := by
      have hquot := hnum_d.div hden_d hZ_pos.ne'
      change HasDerivAt ((fun t => ∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vs t)) ∂su2Haar) /
        (fun t => su2Z (Vs t))) _ s
      convert hquot using 1
      set Z := su2Z (Vs s); set mW := su2Expect (Vs s) (fun z => qdot z.1 W)
      set mD := su2Expect (Vs s) (fun z => qdot z.1 D)
      have h1 : ∫ u, qdot u.1 W * Real.exp (qdot u.1 (Vs s)) ∂su2Haar = mW * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
      have h2 : ∫ u, qdot u.1 D * Real.exp (qdot u.1 (Vs s)) ∂su2Haar = mD * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
      have h1b : ∫ u, qdot u.1 W * (β * qdot u.1 D) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar =
          β * ∫ u, qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vs s)) ∂su2Haar := by
        rw [← MeasureTheory.integral_const_mul]; congr 1; funext u; ring
      have h2b : ∫ u, (β * qdot u.1 D) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar = β * (mD * Z) := by
        rw [show (fun u : SU2 => (β * qdot u.1 D) * Real.exp (qdot u.1 (Vs s))) =
              fun u => β * (qdot u.1 D * Real.exp (qdot u.1 (Vs s))) by funext u; ring,
          MeasureTheory.integral_const_mul, h2]
      have hexp : ∫ u, (qdot u.1 W - mW) * (qdot u.1 D - mD) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar =
          (∫ u, qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vs s)) ∂su2Haar) - mW * mD * Z := by
        have hpt : (fun u : SU2 => (qdot u.1 W - mW) * (qdot u.1 D - mD) * Real.exp (qdot u.1 (Vs s))) =
            fun u => ((qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vs s)) -
              mD * (qdot u.1 W * Real.exp (qdot u.1 (Vs s)))) -
              mW * (qdot u.1 D * Real.exp (qdot u.1 (Vs s)))) + (mW * mD) * Real.exp (qdot u.1 (Vs s)) := by
          funext u; ring
        have hi1 : Integrable (fun u : SU2 => qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vs s))) su2Haar :=
          (((continuous_qdot_su2_sf W).mul (continuous_qdot_su2_sf D)).mul (continuous_qdot_su2_sf (Vs s)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u : SU2 => mD * (qdot u.1 W * Real.exp (qdot u.1 (Vs s)))) su2Haar :=
          (continuous_const.mul ((continuous_qdot_su2_sf W).mul (continuous_qdot_su2_sf (Vs s)).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi3 : Integrable (fun u : SU2 => mW * (qdot u.1 D * Real.exp (qdot u.1 (Vs s)))) su2Haar :=
          (continuous_const.mul ((continuous_qdot_su2_sf D).mul (continuous_qdot_su2_sf (Vs s)).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi4 : Integrable (fun u : SU2 => (mW * mD) * Real.exp (qdot u.1 (Vs s))) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2_sf (Vs s)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi12 : Integrable (fun u : SU2 => qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vs s)) -
            mD * (qdot u.1 W * Real.exp (qdot u.1 (Vs s)))) su2Haar := hi1.sub hi2
        have hi123 : Integrable (fun u : SU2 => (qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vs s)) -
            mD * (qdot u.1 W * Real.exp (qdot u.1 (Vs s)))) -
            mW * (qdot u.1 D * Real.exp (qdot u.1 (Vs s)))) su2Haar := hi12.sub hi3
        rw [hpt, int_add_sf hi123 hi4, int_sub_sf hi12 hi3, int_sub_sf hi1 hi2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1, h2]
        change (∫ u, qdot u.1 W * qdot u.1 D * Real.exp (qdot u.1 (Vs s)) ∂su2Haar) - mD * (mW * Z) - mW * (mD * Z) + mW * mD * Z = _
        ring
      change β * ((∫ u, (qdot u.1 W - mW) * (qdot u.1 D - mD) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar) / Z) =
        ((∫ u, qdot u.1 W * (β * qdot u.1 D) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar) * Z -
          (∫ u, qdot u.1 W * Real.exp (qdot u.1 (Vs s)) ∂su2Haar) *
            (∫ u, (β * qdot u.1 D) * Real.exp (qdot u.1 (Vs s)) ∂su2Haar)) / Z ^ 2
      rw [hexp, h1, h1b, h2b]
      field_simp [hZ_pos.ne']
    have hlin_d : HasDerivAt (fun t => qdot (us t) W) (qdot D W) s := by
      have hlin : (fun t => qdot (us t) W) = fun t => qdot u₁.1 W + t * qdot D W := funext fun t => by
        unfold qdot us; ring
      rw [hlin]; simpa using ((hasDerivAt_id s).mul_const (qdot D W)).const_add (qdot u₁.1 W)
    convert (hE_d.const_mul β).sub (hlin_d.const_mul (β ^ 2 * lamMid)) using 1; ring
  -- Bound |Φ'(s)| for s ∈ [0, 1] by rotating Vs s to r • e₀
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖β ^ 2 * (su2Expect (Vs s) (fun v => (qdot v.1 W - su2Expect (Vs s) (fun z => qdot z.1 W)) *
        (qdot v.1 D - su2Expect (Vs s) (fun z => qdot z.1 D))) - lamMid * qdot D W)‖ ≤
      β ^ 2 * lamRad * Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁ := by
    intro s hs
    set r : ℝ := Real.sqrt (qnormSq (Vs s))
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hus_le1 : Real.sqrt (qnormSq (us s)) ≤ 1 := by
      have hus_eq : us s = fun j => (1 - s) * u₁.1 j + s * u₂.1 j := funext fun j => by
        dsimp only [us, D]; simp only [Pi.sub_apply]; ring
      rw [hus_eq, Real.sqrt_le_iff]; refine ⟨zero_le_one, ?_⟩
      have hcs := qdot_sq_le u₁.1 u₂.1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
      have hdot_le1 : qdot u₁.1 u₂.1 ≤ 1 := by nlinarith
      have hexp : qnormSq (fun j => (1 - s) * u₁.1 j + s * u₂.1 j) =
          (1 - s) ^ 2 * qnormSq u₁.1 + 2 * (1 - s) * s * qdot u₁.1 u₂.1 + s ^ 2 * qnormSq u₂.1 := by
        unfold qnormSq qdot; ring
      rw [hexp, qnormSq_su2, qnormSq_su2]
      have h1ms : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      nlinarith [mul_nonneg h1ms hs.1]
    have hr_hi : r ≤ β * (rR + 1) := by
      have hnorm : qnormSq (Vs s) = β ^ 2 * qnormSq (us s + R) := by
        unfold Vs qnormSq qdot; simp only [Pi.add_apply]; ring
      dsimp only [r]; rw [hnorm, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
      have htri : Real.sqrt (qnormSq (us s + R)) ≤ Real.sqrt (qnormSq (us s)) + rR := by
        have hsq : qnormSq (us s + R) ≤ (Real.sqrt (qnormSq (us s)) + rR) ^ 2 := by
          have hexp : qnormSq (us s + R) = qnormSq (us s) + 2 * qdot (us s) R + qnormSq R := by
            unfold qnormSq qdot; simp only [Pi.add_apply]; ring
          have hcs := qdot_sq_le (us s) R
          have hqdot : qdot (us s) R ≤ Real.sqrt (qnormSq (us s)) * rR := by
            have h1 : qdot (us s) R ^ 2 ≤ (Real.sqrt (qnormSq (us s)) * rR) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (qnormSq_nonneg _), Real.sq_sqrt (qnormSq_nonneg _)]; exact hcs
            nlinarith [mul_nonneg (Real.sqrt_nonneg (qnormSq (us s))) (Real.sqrt_nonneg (qnormSq R))]
          rw [hexp, add_sq, Real.sq_sqrt (qnormSq_nonneg _), Real.sq_sqrt (qnormSq_nonneg _)]
          linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      nlinarith
    have hr_lo : β * max 0 (rR - 1) ≤ r := by
      rw [mul_max_of_nonneg _ _ hβ.le, mul_zero]
      refine max_le hr_nn ?_
      have hnorm : qnormSq (Vs s) = β ^ 2 * qnormSq (us s + R) := by
        unfold Vs qnormSq qdot; simp only [Pi.add_apply]; ring
      dsimp only [r]; rw [hnorm, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
      have htri : rR ≤ Real.sqrt (qnormSq (us s + R)) + Real.sqrt (qnormSq (us s)) := by
        have hR_eq : R = (us s + R) - us s := funext fun j => by simp
        have hexp : qnormSq R = qnormSq (us s + R) - 2 * qdot (us s + R) (us s) + qnormSq (us s) := by
          unfold qnormSq qdot; simp only [Pi.add_apply]; ring
        have hcs := qdot_sq_le (us s + R) (us s)
        have hqdot : -qdot (us s + R) (us s) ≤ Real.sqrt (qnormSq (us s + R)) * Real.sqrt (qnormSq (us s)) := by
          have h1 : (-qdot (us s + R) (us s)) ^ 2 ≤ (Real.sqrt (qnormSq (us s + R)) * Real.sqrt (qnormSq (us s))) ^ 2 := by
            rw [neg_sq, mul_pow, Real.sq_sqrt (qnormSq_nonneg _), Real.sq_sqrt (qnormSq_nonneg _)]; exact hcs
          nlinarith [mul_nonneg (Real.sqrt_nonneg (qnormSq (us s + R))) (Real.sqrt_nonneg (qnormSq (us s)))]
        have hsq : qnormSq R ≤ (Real.sqrt (qnormSq (us s + R)) + Real.sqrt (qnormSq (us s))) ^ 2 := by
          rw [hexp, add_sq, Real.sq_sqrt (qnormSq_nonneg _), Real.sq_sqrt (qnormSq_nonneg _)]; linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      nlinarith
    -- Eigenvalue sandwich: lamLo ≤ lam_par ≤ lam_perp ≤ lamHi
    set lamPar : ℝ := if r = 0 then (1 / 4 : ℝ) else 1 - 3 * su2CPerp r - su2MeanCos r ^ 2
    set lamPerp : ℝ := if r = 0 then (1 / 4 : ℝ) else su2CPerp r
    have hlamLo_le_14 : lamLo ≤ 1 / 4 := by
      dsimp only [lamLo, su2CMin]
      set S := Real.sqrt (9 + (β * (rR + 1)) ^ 2)
      have hS3 : 3 ≤ S := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (S - 3)]
    have heig_bounds : lamLo ≤ lamPar ∧ lamPar ≤ lamPerp ∧ lamPerp ≤ lamHi := by
      by_cases hr0 : r = 0
      · have hmax0 : max 0 (rR - 1) = 0 := by
          have : β * max 0 (rR - 1) ≤ 0 := hr0 ▸ hr_lo
          have hle0 : max 0 (rR - 1) ≤ 0 := nonpos_of_mul_nonpos_right this hβ
          exact le_antisymm hle0 (le_max_left _ _)
        have hhi14 : lamHi = 1 / 4 := by
          dsimp only [lamHi, su2LMax]; rw [hmax0, mul_zero, sq, mul_zero, add_zero]
          have : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]; norm_num
        simp only [lamPar, lamPerp, hr0, ↓reduceIte, hhi14]
        exact ⟨hlamLo_le_14, le_rfl, le_rfl⟩
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        simp only [lamPar, lamPerp, hr0, ↓reduceIte]
        have hlo : lamLo ≤ 1 - 3 * su2CPerp r - su2MeanCos r ^ 2 := by
          have hc := su2MeanCos_deriv_ge_cmin hr_pos hr_hi hβR
          rw [su2CPerp_eq_meanCos_div hr_pos]
          unfold lamLo su2CMin
          linarith [hc, show 3 * (su2MeanCos r / r) = 3 * su2MeanCos r / r by ring]
        have hmid : 1 - 3 * su2CPerp r - su2MeanCos r ^ 2 ≤ su2CPerp r := by
          rw [su2CPerp_eq_meanCos_div hr_pos]
          have hy := (su2MeanCos_enclosure hr_pos).1
          set y := r / (2 + Real.sqrt (4 + r ^ 2))
          have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
          have hm_nn : 0 ≤ su2MeanCos r := hy_nn.trans hy
          have hy_id : y ^ 2 + 4 * (y / r) - 1 = 0 := by
            dsimp only [y]
            set W := Real.sqrt (4 + r ^ 2)
            have hW2 : W ^ 2 = 4 + r ^ 2 := Real.sq_sqrt (by positivity)
            have hWpos : 0 < 2 + W := by positivity
            field_simp [hWpos.ne', hr_pos.ne']; nlinarith
          have h1 : y ^ 2 ≤ su2MeanCos r ^ 2 := by nlinarith
          have h2 : y / r ≤ su2MeanCos r / r := div_le_div_of_nonneg_right hy hr_pos.le
          linarith
        have hhi : su2CPerp r ≤ lamHi := by
          rw [su2CPerp_eq_meanCos_div hr_pos]
          have hu := (su2MeanCos_enclosure hr_pos).2
          have h1 : su2MeanCos r / r ≤ 1 / (1 + Real.sqrt (9 + r ^ 2)) := by
            have hdiv := div_le_div_of_nonneg_right hu hr_pos.le
            have hcancel : r / (1 + Real.sqrt (9 + r ^ 2)) / r = 1 / (1 + Real.sqrt (9 + r ^ 2)) := by
              have hden : 0 < 1 + Real.sqrt (9 + r ^ 2) := by positivity
              field_simp [hr_pos.ne', hden.ne']
            linarith
          refine h1.trans ?_
          dsimp only [lamHi, su2LMax]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hsq : (β * max 0 (rR - 1)) ^ 2 ≤ r ^ 2 := by
            have hnn : 0 ≤ β * max 0 (rR - 1) := mul_nonneg hβ.le (le_max_left _ _)
            nlinarith
          linarith [Real.sqrt_le_sqrt (by linarith : 9 + (β * max 0 (rR - 1)) ^ 2 ≤ 9 + r ^ 2)]
        exact ⟨hlo, hmid, hhi⟩
    have hpar_diff : |lamPar - lamMid| ≤ lamRad := by
      dsimp only [lamMid, lamRad]; rw [abs_le]; constructor <;> linarith [heig_bounds.1, heig_bounds.2.1, heig_bounds.2.2]
    have hperp_diff : |lamPerp - lamMid| ≤ lamRad := by
      dsimp only [lamMid, lamRad]; rw [abs_le]; constructor <;> linarith [heig_bounds.1, heig_bounds.2.1, heig_bounds.2.2]
    -- Rotate Vs s to r • e₀ via a ∈ SU2 (a = 1 if r = 0, a = Vs s / r if r > 0)
    have hrot : ∃ a : SU2, (∀ j, Vs s j = SU2.qmul a.1 (fun k => r * e0Vec k) j) := by
      by_cases hr0 : r = 0
      · have hV0 : Vs s = 0 := funext fun k => by
          have hq0 : qnormSq (Vs s) = 0 := (Real.sqrt_eq_zero (qnormSq_nonneg _)).mp hr0
          unfold qnormSq qdot at hq0; simp only [← sq] at hq0
          have hsq : Vs s k ^ 2 = 0 := by
            fin_cases k
            · change Vs s 0 ^ 2 = 0; nlinarith [sq_nonneg (Vs s 0), sq_nonneg (Vs s 1), sq_nonneg (Vs s 2), sq_nonneg (Vs s 3)]
            · change Vs s 1 ^ 2 = 0; nlinarith [sq_nonneg (Vs s 0), sq_nonneg (Vs s 1), sq_nonneg (Vs s 2), sq_nonneg (Vs s 3)]
            · change Vs s 2 ^ 2 = 0; nlinarith [sq_nonneg (Vs s 0), sq_nonneg (Vs s 1), sq_nonneg (Vs s 2), sq_nonneg (Vs s 3)]
            · change Vs s 3 ^ 2 = 0; nlinarith [sq_nonneg (Vs s 0), sq_nonneg (Vs s 1), sq_nonneg (Vs s 2), sq_nonneg (Vs s 3)]
          exact sq_eq_zero_iff.mp hsq
        refine ⟨1, fun j => ?_⟩
        rw [hV0, hr0]; fin_cases j <;> simp [e0Vec, SU2.qmul]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        have ha_unit : (Vs s 0 / r) ^ 2 + (Vs s 1 / r) ^ 2 + (Vs s 2 / r) ^ 2 + (Vs s 3 / r) ^ 2 = 1 := by
          have hr2 : r ^ 2 = qnormSq (Vs s) := Real.sq_sqrt (qnormSq_nonneg _)
          unfold qnormSq qdot at hr2; field_simp [hr_pos.ne']; linarith
        refine ⟨⟨fun k => Vs s k / r, ha_unit⟩, fun j => ?_⟩
        fin_cases j <;> simp [SU2.qmul, e0Vec] <;> field_simp [hr_pos.ne']
    obtain ⟨a, ha⟩ := hrot
    let W' : Fin 4 → ℝ := SU2.qmul a⁻¹.1 W
    let D' : Fin 4 → ℝ := SU2.qmul a⁻¹.1 D
    have hdot_rot : ∀ (u : SU2) (X : Fin 4 → ℝ), qdot (a * u).1 X = qdot u.1 (SU2.qmul a⁻¹.1 X) := fun u X => by
      change qdot (SU2.qmul a.1 u.1) X = qdot u.1 (SU2.qmul (SU2.qconj a.1) X)
      unfold qdot SU2.qmul SU2.qconj; simp; ring
    have hVs_rot : ∀ u : SU2, qdot (a * u).1 (Vs s) = qdot u.1 (fun k => r * e0Vec k) := fun u => by
      have h1 : Vs s = SU2.qmul a.1 (fun k => r * e0Vec k) := funext ha
      rw [h1, hdot_rot]
      have h2 : SU2.qmul a⁻¹.1 (SU2.qmul a.1 (fun k => r * e0Vec k)) = fun k => r * e0Vec k := by
        funext k; have hu := a.2
        change SU2.qmul (SU2.qconj a.1) (SU2.qmul a.1 (fun k => r * e0Vec k)) k = r * e0Vec k
        fin_cases k
        · unfold SU2.qmul SU2.qconj e0Vec; simp; linear_combination r * hu
        · unfold SU2.qmul SU2.qconj e0Vec; simp; ring
        · unfold SU2.qmul SU2.qconj e0Vec; simp; ring
        · unfold SU2.qmul SU2.qconj e0Vec; simp; ring
      rw [h2]
    have hZ_rot : su2Z (Vs s) = su2Z (fun k => r * e0Vec k) := by
      unfold su2Z; rw [← integral_su2Haar_mul_left a]; simp_rw [hVs_rot]
    have hE_rot : ∀ g : SU2 → ℝ, su2Expect (Vs s) g = su2Expect (fun k => r * e0Vec k) (fun u => g (a * u)) := fun g => by
      unfold su2Expect; rw [hZ_rot, ← integral_su2Haar_mul_left a]; simp_rw [hVs_rot]
    have hcov_rot : su2Expect (Vs s) (fun v => (qdot v.1 W - su2Expect (Vs s) (fun z => qdot z.1 W)) *
          (qdot v.1 D - su2Expect (Vs s) (fun z => qdot z.1 D))) =
        lamPar * (W' 0 * D' 0) + lamPerp * (W' 1 * D' 1 + W' 2 * D' 2 + W' 3 * D' 3) := by
      rw [hE_rot, hE_rot (fun z => qdot z.1 W), hE_rot (fun z => qdot z.1 D)]
      simp_rw [hdot_rot _ W, hdot_rot _ D]
      exact su2_cov_qdot_axis_diag hr_nn W' D'
    have hDW_eq : qdot D W = qdot D' W' := by
      dsimp only [W', D']; change qdot D W = qdot (SU2.qmul (SU2.qconj a.1) D) (SU2.qmul (SU2.qconj a.1) W)
      have hu := a.2; unfold qdot SU2.qmul SU2.qconj; simp
      linear_combination -(D 0 * W 0 + D 1 * W 1 + D 2 * W 2 + D 3 * W 3) * hu
    have hnormW' : qnormSq W' = qnormSq W := by
      dsimp only [W']; rw [qnormSq_qmul_sf, qnormSq_su2, one_mul]
    have hnormD' : qnormSq D' = qnormSq D := by
      dsimp only [D']; rw [qnormSq_qmul_sf, qnormSq_su2, one_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hβ), hcov_rot, hDW_eq]
    have hsub_eq : lamPar * (W' 0 * D' 0) + lamPerp * (W' 1 * D' 1 + W' 2 * D' 2 + W' 3 * D' 3) - lamMid * qdot D' W' =
        (lamPar - lamMid) * (W' 0 * D' 0) + (lamPerp - lamMid) * (W' 1 * D' 1) +
        (lamPerp - lamMid) * (W' 2 * D' 2) + (lamPerp - lamMid) * (W' 3 * D' 3) := by
      unfold qdot; ring
    have hcs4 : |W' 0 * D' 0| + |W' 1 * D' 1| + |W' 2 * D' 2| + |W' 3 * D' 3| ≤
        Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁ := by
      have hsq : (|W' 0| * |D' 0| + |W' 1| * |D' 1| + |W' 2| * |D' 2| + |W' 3| * |D' 3|) ^ 2 ≤
          (Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (qnormSq_nonneg W), su2ChordDist, su2ChordSq,
          Real.sq_sqrt (qnormSq_nonneg D), ← hnormW', ← hnormD']
        have hcs := qdot_sq_le (fun k => |W' k|) (fun k => |D' k|)
        have hq1 : qnormSq (fun k => |W' k|) = qnormSq W' := by
          unfold qnormSq qdot; simp only [abs_mul_abs_self]
        have hq2 : qnormSq (fun k => |D' k|) = qnormSq D' := by
          unfold qnormSq qdot; simp only [abs_mul_abs_self]
        rw [hq1, hq2] at hcs; exact hcs
      have hcd_nn : 0 ≤ su2ChordDist u₂ u₁ := Real.sqrt_nonneg _
      have hlhs_nn : 0 ≤ |W' 0| * |D' 0| + |W' 1| * |D' 1| + |W' 2| * |D' 2| + |W' 3| * |D' 3| := by positivity
      have hrhs_nn : 0 ≤ Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁ := mul_nonneg (Real.sqrt_nonneg _) hcd_nn
      simp only [abs_mul]
      nlinarith [hsq, hlhs_nn, hrhs_nn]
    have hlamRad_nn : 0 ≤ lamRad := by dsimp only [lamRad]; linarith [heig_bounds.1, heig_bounds.2.1, heig_bounds.2.2]
    have hdiff_le : |(lamPar - lamMid) * (W' 0 * D' 0) + (lamPerp - lamMid) * (W' 1 * D' 1) +
        (lamPerp - lamMid) * (W' 2 * D' 2) + (lamPerp - lamMid) * (W' 3 * D' 3)| ≤
        lamRad * (Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁) := by
      have ht1 := abs_add_le ((lamPar - lamMid) * (W' 0 * D' 0) + (lamPerp - lamMid) * (W' 1 * D' 1) +
          (lamPerp - lamMid) * (W' 2 * D' 2)) ((lamPerp - lamMid) * (W' 3 * D' 3))
      have ht2 := abs_add_le ((lamPar - lamMid) * (W' 0 * D' 0) + (lamPerp - lamMid) * (W' 1 * D' 1))
          ((lamPerp - lamMid) * (W' 2 * D' 2))
      have ht3 := abs_add_le ((lamPar - lamMid) * (W' 0 * D' 0)) ((lamPerp - lamMid) * (W' 1 * D' 1))
      have h0 : |(lamPar - lamMid) * (W' 0 * D' 0)| ≤ lamRad * |W' 0 * D' 0| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hpar_diff (abs_nonneg _)
      have h1 : |(lamPerp - lamMid) * (W' 1 * D' 1)| ≤ lamRad * |W' 1 * D' 1| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hperp_diff (abs_nonneg _)
      have h2 : |(lamPerp - lamMid) * (W' 2 * D' 2)| ≤ lamRad * |W' 2 * D' 2| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hperp_diff (abs_nonneg _)
      have h3 : |(lamPerp - lamMid) * (W' 3 * D' 3)| ≤ lamRad * |W' 3 * D' 3| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hperp_diff (abs_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left hcs4 hlamRad_nn
      linarith
    rw [hsub_eq]
    calc β ^ 2 * _ ≤ β ^ 2 * (lamRad * (Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁)) :=
          mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg β)
      _ = β ^ 2 * lamRad * Real.sqrt (qnormSq W) * su2ChordDist u₂ u₁ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hΦ_deriv s).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hΦ1, hΦ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Sharp `psiSU2` tangent-sandwich error at `s₀ = β² (1 + R²)` across ALL `R ∈ [0, 5]` and `0 < β ≤ 1/2`:
`-(25 * β⁴ / ((S₅ + 3) * (1 + S₅)²)) ≤ psiSU2 s - psiSU2 s₀ - psiSU2' s₀ * (s - s₀) ≤ 0`
where `S₅ = √(9 + 16 * β²)`! -/
private lemma psiSU2_tangent_sandwich_sharp_R5 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1 / 2)
    (R : Fin 4 → ℝ) (hR : qnormSq R ≤ 25) (u : SU2) :
    let s0 := β ^ 2 * (1 + qnormSq R)
    let s := qnormSq (fun j => β * (u.1 j + R j))
    let S5 := Real.sqrt (9 + 16 * β ^ 2)
    (-(25 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2)) ≤ psiSU2 s - psiSU2 s0 - psiSU2' s0 * (s - s0) ∧
      psiSU2 s - psiSU2 s0 - psiSU2' s0 * (s - s0) ≤ 0) := by
  intro s0 s S5
  have hrR : Real.sqrt (qnormSq R) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  set rR := Real.sqrt (qnormSq R)
  have hrR_nn : 0 ≤ rR := Real.sqrt_nonneg _
  have hrR2 : rR ^ 2 = qnormSq R := Real.sq_sqrt (qnormSq_nonneg R)
  have hs0_pos : 0 < s0 := by dsimp only [s0]; have := qnormSq_nonneg R; positivity
  have hs_nn : 0 ≤ s := qnormSq_nonneg _
  have hts_global := psiSU2_tangent_sandwich_sharp hs0_pos hs_nn
  refine ⟨?_, hts_global.2⟩
  have hs_diff : s - s0 = 2 * β ^ 2 * qdot u.1 R := by
    dsimp only [s, s0]; have hu := u.2; unfold qnormSq qdot; linear_combination β ^ 2 * hu
  have hsq_diff : (s - s0) ^ 2 ≤ 4 * β ^ 4 * rR ^ 2 := by
    rw [hs_diff, hrR2]
    have hcs := qdot_sq_le u.1 R; rw [qnormSq_su2, one_mul] at hcs
    have hpow : (2 * β ^ 2 * qdot u.1 R) ^ 2 = 4 * β ^ 4 * qdot u.1 R ^ 2 := by ring
    rw [hpow]; nlinarith [sq_nonneg (β ^ 2)]
  -- Case 1: rR ≤ 1 uses global 1/384 directly (since 4/384 = 1/96 ≤ 25/((S5+3)(1+S5)^2))
  by_cases hrR1 : rR ≤ 1
  · have hS5_le : S5 ≤ 7 / 2 := by
      dsimp only [S5]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    have hden_le : (S5 + 3) * (1 + S5) ^ 2 ≤ 150 := by
      have hS5_nn : 0 ≤ S5 := Real.sqrt_nonneg _
      have hsq1 : (1 + S5) ^ 2 ≤ (9 / 2) ^ 2 := by nlinarith
      have h1 : 0 ≤ S5 + 3 := by linarith
      nlinarith [mul_le_mul (show S5 + 3 ≤ 13 / 2 by linarith) hsq1 (sq_nonneg (1 + S5)) (by norm_num : (0 : ℝ) ≤ 13 / 2)]
    have hrR2_le1 : rR ^ 2 ≤ 1 := by nlinarith
    have h1 : (1 / 384 : ℝ) * (s - s0) ^ 2 ≤ (1 / 96 : ℝ) * β ^ 4 := by nlinarith [sq_nonneg (β ^ 2)]
    have h2 : (1 / 96 : ℝ) * β ^ 4 ≤ 25 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (β ^ 2)]
    linarith [hts_global.1]
  · push Not at hrR1
    set sMin : ℝ := β ^ 2 * (rR - 1) ^ 2
    have hsMin_pos : 0 < sMin := mul_pos (sq_pos_of_pos hβ_pos) (sq_pos_of_pos (sub_pos.mpr hrR1))
    have hs_ge_sMin : sMin ≤ s := by
      have hcs := qdot_sq_le u.1 R; rw [qnormSq_su2, one_mul] at hcs
      have hdot_ge : -rR ≤ qdot u.1 R := by
        have h1 : qdot u.1 R ^ 2 ≤ rR ^ 2 := by rwa [hrR2]
        nlinarith
      have hs_eq : s = β ^ 2 * (1 + rR ^ 2 + 2 * qdot u.1 R) := by
        dsimp only [s]; rw [hrR2]; have hu := u.2; unfold qnormSq qdot; linear_combination β ^ 2 * hu
      rw [hs_eq]; dsimp only [sMin]; nlinarith [sq_nonneg β]
    have hs0_ge_sMin : sMin ≤ s0 := by
      dsimp only [sMin, s0]; rw [← hrR2]; nlinarith [sq_nonneg β]
    -- On [sMin, ∞), -psiSU2''(x) ≤ M(rR) := 1 / (2 * (Sr + 3) * (1 + Sr)^2)
    set Sr : ℝ := Real.sqrt (9 + sMin)
    set M : ℝ := 1 / (2 * (Sr + 3) * (1 + Sr) ^ 2)
    have hM_bound : -(M / 2) * (s - s0) ^ 2 ≤ psiSU2 s - psiSU2 s0 - psiSU2' s0 * (s - s0) := by
      have hmono' : ∀ a b : ℝ, sMin ≤ a → a ≤ b → -M * (b - a) ≤ psiSU2' b - psiSU2' a := by
        intro a b ha hab
        rcases hab.eq_or_lt with rfl | hlt
        · simp
        · have hcont' : ContinuousOn psiSU2' (Icc a b) := fun x hx =>
            let ⟨_, hd, _, _, _⟩ := psiSU2_second_deriv_sharp (lt_of_lt_of_le hsMin_pos (ha.trans hx.1))
            hd.continuousAt.continuousWithinAt
          have hdiff' : DifferentiableOn ℝ psiSU2' (Ioo a b) := fun x hx =>
            let ⟨_, hd, _, _, _⟩ := psiSU2_second_deriv_sharp (lt_of_lt_of_le hsMin_pos (ha.trans hx.1.le))
            hd.differentiableAt.differentiableWithinAt
          obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope psiSU2' hlt hcont' hdiff'
          obtain ⟨d2, hd2, _, hdec, _⟩ := psiSU2_second_deriv_sharp (lt_of_lt_of_le hsMin_pos (ha.trans hc.1.le))
          have hSc : Sr ≤ Real.sqrt (9 + c) := Real.sqrt_le_sqrt (by linarith [hc.1])
          have hMle : -M ≤ d2 := by
            refine le_trans ?_ hdec
            dsimp only [M]
            have hSr_nn : 0 ≤ Sr := Real.sqrt_nonneg _
            have hden : 2 * (Sr + 3) * (1 + Sr) ^ 2 ≤ 2 * (Real.sqrt (9 + c) + 3) * (1 + Real.sqrt (9 + c)) ^ 2 :=
              mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
            have := one_div_le_one_div_of_le (by positivity) hden
            linarith
          rw [hd2.deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
          nlinarith [sub_pos.mpr hlt]
      -- Same 1D MVT as psiSU2_tangent_sandwich_sharp on [sMin, ∞)
      let hL : ℝ → ℝ := fun x => psiSU2 x - psiSU2 s0 - psiSU2' s0 * (x - s0) + (M / 2) * (x - s0) ^ 2
      have hhasPsi : ∀ x > 0, HasDerivAt psiSU2 (psiSU2' x) x := fun x hx => by
        have hZd : HasDerivAt (fun r : ℝ => Real.log (su2Z (fun k => r * e0Vec k))) (su2Mean (Real.sqrt x)) (Real.sqrt x) := by
          have h1 : (fun r : ℝ => Real.log (su2Z (fun k => r * e0Vec k))) =
              fun r => Real.log (2 / Real.pi) + Real.log (su2Z1 r) := funext fun r => by
            rw [su2Z_e0_eq_su2Z1 r, Real.log_mul (by positivity) (su2Z1_pos r).ne']
          rw [h1, su2Mean_eq_su2MeanCos]
          have hdZ := hasDerivAt_su2Z1 (Real.sqrt x)
          simpa [su2MeanCos] using (hdZ.log (su2Z1_pos _).ne').const_add (Real.log (2 / Real.pi))
        have h2 := hZd.comp x (Real.hasDerivAt_sqrt hx.ne')
        have hval : su2Mean (Real.sqrt x) * (1 / (2 * Real.sqrt x)) = psiSU2' x := by unfold psiSU2'; ring
        rwa [hval] at h2
      have hhL_d : ∀ x > 0, HasDerivAt hL ((psiSU2' x - psiSU2' s0) + M * (x - s0)) x := fun x hx => by
        have hsub : HasDerivAt (fun y : ℝ => y - s0) 1 x := (hasDerivAt_id x).sub_const s0
        have h1 : HasDerivAt (fun y => psiSU2' s0 * (y - s0)) (psiSU2' s0) x := by
          simpa using hsub.const_mul (psiSU2' s0)
        have h2 : HasDerivAt (fun y => (M / 2) * (y - s0) ^ 2) (M * (x - s0)) x := by
          have h2' := (hsub.pow 2).const_mul (M / 2)
          convert h2' using 1; norm_num; ring
        convert (((hhasPsi x hx).sub_const (psiSU2 s0)).sub h1).add h2 using 1
      have hL0 : hL s0 = 0 := by simp [hL]
      rcases lt_trichotomy s s0 with hlt | heq | hgt
      · obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hL hlt
          (fun x hx => (hhL_d x (lt_of_lt_of_le hsMin_pos (hs_ge_sMin.trans hx.1))).continuousAt.continuousWithinAt)
          (fun x hx => (hhL_d x (lt_of_lt_of_le hsMin_pos (hs_ge_sMin.trans hx.1.le))).differentiableAt.differentiableWithinAt)
        rw [(hhL_d c (lt_of_lt_of_le hsMin_pos (hs_ge_sMin.trans hc.1.le))).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq
        have hc' := hmono' c s0 (hs_ge_sMin.trans hc.1.le) hc.2.le
        dsimp only [hL] at hceq hL0; nlinarith [sub_pos.mpr hlt]
      · rw [heq]; ring_nf; exact le_rfl
      · obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope hL hgt
          (fun x hx => (hhL_d x (lt_of_lt_of_le hsMin_pos (hs0_ge_sMin.trans hx.1))).continuousAt.continuousWithinAt)
          (fun x hx => (hhL_d x (lt_of_lt_of_le hsMin_pos (hs0_ge_sMin.trans hx.1.le))).differentiableAt.differentiableWithinAt)
        rw [(hhL_d c (lt_of_lt_of_le hsMin_pos (hs0_ge_sMin.trans hc.1.le))).deriv, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hceq
        have hc' := hmono' s0 c hs0_ge_sMin hc.1.le
        dsimp only [hL] at hceq hL0; nlinarith [sub_pos.mpr hgt]
    -- Monotonicity of g(t) = t^2 / ((S(t) + 3) * (1 + S(t))^2) on [1, 5] for β ≤ 1/2!
    let Sfun : ℝ → ℝ := fun t => Real.sqrt (9 + β ^ 2 * (t - 1) ^ 2)
    let gfun : ℝ → ℝ := fun t => t ^ 2 / ((Sfun t + 3) * (1 + Sfun t) ^ 2)
    have hg_mono : gfun rR ≤ gfun 5 := by
      have hg_deriv : ∀ t ∈ Icc (1 : ℝ) 5, HasDerivAt gfun
          (t * (2 * Sfun t * (1 + Sfun t) * (Sfun t + 3) - t * (t - 1) * β ^ 2 * (3 * Sfun t + 7)) /
            (Sfun t * (Sfun t + 3) ^ 2 * (1 + Sfun t) ^ 3)) t := by
        intro t ht
        have hpos_in : 0 < 9 + β ^ 2 * (t - 1) ^ 2 := by positivity
        have hSt_pos : 0 < Sfun t := Real.sqrt_pos.mpr hpos_in
        have hinner : HasDerivAt (fun x : ℝ => 9 + β ^ 2 * (x - 1) ^ 2) (2 * β ^ 2 * (t - 1)) t := by
          have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
          have h1 := ((hsub.pow 2).const_mul (β ^ 2)).const_add 9
          convert h1 using 1; norm_num; ring
        have hS_d : HasDerivAt Sfun (β ^ 2 * (t - 1) / Sfun t) t := by
          have h1 := (Real.hasDerivAt_sqrt hpos_in.ne').comp t hinner
          dsimp only [Sfun]; convert h1 using 1; field_simp [hSt_pos.ne']
        have hden_d : HasDerivAt (fun x => (Sfun x + 3) * (1 + Sfun x) ^ 2)
            ((3 * Sfun t + 7) * (1 + Sfun t) * (β ^ 2 * (t - 1) / Sfun t)) t := by
          have h1 := hS_d.add_const 3
          have h2 := (hS_d.const_add 1).pow 2
          convert h1.mul h2 using 1; norm_num; ring
        have ht2_d : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_id t).pow 2
        have hden_pos : 0 < (Sfun t + 3) * (1 + Sfun t) ^ 2 := by positivity
        convert ht2_d.div hden_d hden_pos.ne' using 1
        have h1S : 0 < 1 + Sfun t := by linarith
        have hS3 : 0 < Sfun t + 3 := by linarith
        field_simp [hSt_pos.ne', h1S.ne', hS3.ne']
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 1 5)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg_deriv t (interior_subset ht)).deriv]
          rw [interior_Icc] at ht
          have hS3 : 3 ≤ Sfun t := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
          have hnum : 0 ≤ 2 * Sfun t * (1 + Sfun t) * (Sfun t + 3) - t * (t - 1) * β ^ 2 * (3 * Sfun t + 7) := by
            have htb : t * (t - 1) * β ^ 2 ≤ 5 := by
              have h1 : t * (t - 1) ≤ 20 := by nlinarith [ht.1, ht.2]
              have h2 : β ^ 2 ≤ 1 / 4 := by nlinarith
              nlinarith
            have h3S : 0 < 3 * Sfun t + 7 := by linarith
            have h3 : t * (t - 1) * β ^ 2 * (3 * Sfun t + 7) ≤ 5 * (3 * Sfun t + 7) :=
              mul_le_mul_of_nonneg_right htb h3S.le
            have hcub : 2 * Sfun t * (1 + Sfun t) * (Sfun t + 3) - 5 * (3 * Sfun t + 7) =
                (Sfun t - 3) * (2 * Sfun t ^ 2 + 14 * Sfun t + 33) + 64 := by ring
            nlinarith
          have ht0 : 0 ≤ t := by linarith [ht.1]
          have hden : 0 < Sfun t * (Sfun t + 3) ^ 2 * (1 + Sfun t) ^ 3 := by positivity
          exact div_nonneg (mul_nonneg ht0 hnum) hden.le)
      exact hmono ⟨hrR1.le, hrR⟩ ⟨by norm_num, le_rfl⟩ hrR
    have hM_le : (M / 2) * (s - s0) ^ 2 ≤ 25 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2) := by
      have h1 : (M / 2) * (s - s0) ^ 2 ≤ β ^ 4 * gfun rR := by
        have hM_nn : 0 ≤ M / 2 := by dsimp only [M]; positivity
        calc (M / 2) * (s - s0) ^ 2 ≤ (M / 2) * (4 * β ^ 4 * rR ^ 2) := mul_le_mul_of_nonneg_left hsq_diff hM_nn
          _ = β ^ 4 * gfun rR := by
              have hSr_eq : Sr = Sfun rR := by dsimp only [Sr, Sfun, sMin]; rfl
              dsimp only [M, gfun]; rw [hSr_eq]; ring
      have h5 : β ^ 4 * gfun 5 = 25 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2) := by
        dsimp only [gfun, Sfun, S5]
        rw [show (5 - 1 : ℝ) ^ 2 = 16 by norm_num, mul_comm (β ^ 2) 16]; ring
      have h2 := mul_le_mul_of_nonneg_left hg_mono (by positivity : 0 ≤ β ^ 4)
      linarith
    linarith

/-- Per-slot sharp Bhatia–Davis + `B⁴` Beckmann + `R`-dependent residual contraction coefficient! -/
def slotCoeffBD (β rR : ℝ) : ℝ :=
  let S5 := Real.sqrt (9 + 16 * β ^ 2)
  let E := 150 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2)
  let eE := Real.exp E
  let lamHi := su2LMax (β * max 0 (rR - 1))
  let lamLo := su2CMin (β * (rR + 1))
  let lamMid := (lamHi + lamLo) / 2
  let lamRad := (lamHi - lamLo) / 2
  β ^ 2 * (((eE + 1) / 8 + (eE - 1) / (4 * Real.sqrt 3)) * lamMid + (eE / 3) * lamRad)

/-- **Master Sharp Decimated Single-Link Chordal-`W₁` Contraction (Bhatia–Davis + `B⁴` Beckmann + `R`-Residual)**:
For ANY `0 < β ≤ 1 / 2`, ANY `R, R' : Fin 6 → Fin 4 → ℝ` with `qnormSq (R k) ≤ 25` and `qnormSq (R' k) ≤ 25`,
and ANY uniform slot upper bound `C_slot` with `∀ rR ∈ Icc 0 5, slotCoeffBD β rR ≤ C_slot`,
every chordal `c`-Lipschitz `f : SU2 → ℝ` satisfies:
`|su2TiltedExpect Φ' f - su2TiltedExpect Φ f| ≤ C_slot * c * ∑ k : Fin 6, √(qnormSq (R' k - R k))`! -/
theorem decimated_singleLink_chordal_w1_bhatia_davis_scaled {β C_slot : ℝ}
    (hβ_pos : 0 < β) (hβ_le : β ≤ 1 / 2)
    (hC_slot : ∀ rR ∈ Icc (0 : ℝ) 5, slotCoeffBD β rR ≤ C_slot)
    (R R' : Fin 6 → Fin 4 → ℝ)
    (hR : ∀ k : Fin 6, qnormSq (R k) ≤ 25)
    (hR' : ∀ k : Fin 6, qnormSq (R' k) ≤ 25)
    {f : SU2 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w) :
    |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) f -
     su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) f| ≤
      C_slot * c * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by
  -- First reduce to c = 1 (c = 0 gives constant f)
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hconst : f = fun _ => f 1 := funext fun u => by
      have h0 : |f u - f 1| ≤ 0 := by simpa using hf u 1
      linarith [abs_nonpos_iff.mp h0]
    rw [hconst]
    have hE : ∀ (Φ : SU2 → ℝ), Continuous Φ → su2TiltedExpect Φ (fun _ => f 1) = f 1 := fun Φ hΦ => by
      unfold su2TiltedExpect; rw [MeasureTheory.integral_const_mul]
      exact mul_div_cancel_right₀ _ (su2TiltedZ_pos hΦ).ne'
    have hΦ_cont : ∀ S : Fin 6 → Fin 4 → ℝ, Continuous (fun u : SU2 => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + S k j)))) :=
      fun S => continuous_finset_sum_dp _ fun k _ =>
        (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord_sf j).add continuous_const)).log
          fun u => (su2Z_pos_local _).ne'
    rw [hE _ (hΦ_cont R'), hE _ (hΦ_cont R), sub_self, abs_zero, mul_zero, zero_mul]
  -- Reduce to g = f / c (1-Lipschitz)
  suffices hunit : ∀ (g : SU2 → ℝ), IsChordalLip1 g →
      |su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) g -
       su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) g| ≤
      C_slot * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) by
    let g : SU2 → ℝ := fun u => f u / c
    have hg : IsChordalLip1 g := fun u w => by
      dsimp only [g]; rw [← sub_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
      simpa [mul_comm] using hf u w
    have h1 := hunit g hg
    have hsc : ∀ (Φ : SU2 → ℝ), su2TiltedExpect Φ f = c * su2TiltedExpect Φ g := fun Φ => by
      unfold su2TiltedExpect g
      rw [show (fun u : SU2 => f u * Real.exp (Φ u)) = fun u => c * (f u / c * Real.exp (Φ u)) by
        funext u; field_simp [hc_pos.ne'], MeasureTheory.integral_const_mul, mul_div_assoc]
    rw [hsc, hsc, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * _ ≤ c * (C_slot * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k))) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = C_slot * c * ∑ k : Fin 6, Real.sqrt (qnormSq (R' k - R k)) := by ring
  intro g hg
  have hg_cont : Continuous g := continuous_of_isChordalLip1_sf hg
  let W : Fin 6 → Fin 4 → ℝ := fun k => R' k - R k
  let Rt : ℝ → Fin 6 → Fin 4 → ℝ := fun t k j => R k j + t * W k j
  have hRt_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 6, qnormSq (Rt t k) ≤ 25 := fun t ht k => by
    have hconv : Rt t k = fun j => (1 - t) * R k j + t * R' k j := funext fun j => by
      dsimp only [Rt, W]; simp only [Pi.sub_apply]; ring
    rw [hconv]
    have hcs := qdot_sq_le (R k) (R' k)
    have hdot_le : qdot (R k) (R' k) ≤ 25 := by
      have : qdot (R k) (R' k) ^ 2 ≤ 625 := hcs.trans (by nlinarith [hR k, hR' k, qnormSq_nonneg (R k), qnormSq_nonneg (R' k)])
      nlinarith
    have hexp : qnormSq (fun j => (1 - t) * R k j + t * R' k j) =
        (1 - t) ^ 2 * qnormSq (R k) + 2 * (1 - t) * t * qdot (R k) (R' k) + t ^ 2 * qnormSq (R' k) := by
      unfold qnormSq qdot; ring
    rw [hexp]
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith [hR k, hR' k, mul_nonneg h1mt ht.1]
  let Φ : ℝ → SU2 → ℝ := fun t u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt t k j)))
  let hterm : ℝ → Fin 6 → SU2 → ℝ := fun t k u =>
    β * su2Expect (fun j => β * (u.1 j + Rt t k j)) (fun v => qdot v.1 (W k))
  let Φ' : ℝ → SU2 → ℝ := fun t u => ∑ k : Fin 6, hterm t k u
  let Ψ : ℝ → ℝ := fun t => su2TiltedExpect (Φ t) g
  have hΨ0 : Ψ 0 = su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R k j)))) g := by
    dsimp only [Ψ, Φ, Rt]; congr 1; funext u; refine Finset.sum_congr rfl fun k _ => ?_; congr 2; funext j; simp
  have hΨ1 : Ψ 1 = su2TiltedExpect (fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + R' k j)))) g := by
    dsimp only [Ψ, Φ, Rt, W]; congr 1; funext u; refine Finset.sum_congr rfl fun k _ => ?_; congr 2; funext j; simp
  have hΦ_cont : ∀ t, Continuous (Φ t) := fun t =>
    continuous_finset_sum_dp _ fun k _ =>
      (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord_sf j).add continuous_const)).log
        fun u => (su2Z_pos_local _).ne'
  have hterm_cont : ∀ t k, Continuous (hterm t k) := fun t k => by
    dsimp only [hterm]; refine continuous_const.mul ?_
    unfold su2Expect
    refine Continuous.div ?_ (continuous_su2Z_of_continuous' fun j =>
        continuous_const.mul ((continuous_su2_coord_sf j).add continuous_const)) (fun u => (su2Z_pos_local _).ne')
    refine continuous_iff_continuousAt.mpr fun u0 => ?_
    refine continuousAt_of_dominated (μ := su2Haar)
      (bound := fun _ => Real.sqrt (qnormSq (W k)) * Real.exp (β * (1 + Real.sqrt (qnormSq (Rt t k))))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun u => ((continuous_qdot_su2_sf (W k)).mul (continuous_qdot_su2_sf _).rexp).aestronglyMeasurable
    · refine Eventually.of_forall fun u => Eventually.of_forall fun v => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hdotW : |qdot v.1 (W k)| ≤ Real.sqrt (qnormSq (W k)) :=
        (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le v.1 (W k))
      have hdotV : qdot v.1 (fun j => β * (u.1 j + Rt t k j)) ≤ β * (1 + Real.sqrt (qnormSq (Rt t k))) := by
        have hlin : qdot v.1 (fun j => β * (u.1 j + Rt t k j)) = β * (qdot v.1 u.1 + qdot v.1 (Rt t k)) := by unfold qdot; ring
        rw [hlin]
        have h1 : qdot v.1 u.1 ≤ 1 := by have := qdot_sq_le v.1 u.1; rw [qnormSq_su2, qnormSq_su2] at this; nlinarith
        have h2 : qdot v.1 (Rt t k) ≤ Real.sqrt (qnormSq (Rt t k)) := (le_abs_self _).trans
          ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le v.1 (Rt t k)))
        nlinarith
      exact mul_le_mul hdotW (Real.exp_le_exp.mpr hdotV) (Real.exp_pos _).le (Real.sqrt_nonneg _)
    · exact integrable_const _
    · refine Eventually.of_forall fun v => Continuous.continuousAt (continuous_const.mul (Continuous.rexp ?_))
      unfold qdot
      exact ((((continuous_const.mul (continuous_const.mul ((continuous_su2_coord_sf 0).add continuous_const))).add
        (continuous_const.mul (continuous_const.mul ((continuous_su2_coord_sf 1).add continuous_const)))).add
        (continuous_const.mul (continuous_const.mul ((continuous_su2_coord_sf 2).add continuous_const)))).add
        (continuous_const.mul (continuous_const.mul ((continuous_su2_coord_sf 3).add continuous_const))))
  have hΦ'_cont : ∀ t, Continuous (Φ' t) := fun t => continuous_finset_sum_dp _ fun k _ => hterm_cont t k
  -- Differentiate Ψ(t) = su2TiltedExpect (Φ t) g (identical to double_perfect_4d_decimation_push!)
  have hΦ_deriv : ∀ t u, HasDerivAt (fun s => Φ s u) (Φ' t u) t := by
    intro t u
    have hk : ∀ k : Fin 6, HasDerivAt (fun s => Real.log (su2Z (fun j => β * (u.1 j + Rt s k j)))) (hterm t k u) t := by
      intro k
      set V0 : Fin 4 → ℝ := fun j => β * (u.1 j + R k j)
      set bW : Fin 4 → ℝ := fun j => β * W k j
      have hlin : ∀ s j, β * (u.1 j + Rt s k j) = V0 j + s * bW j := fun s j => by dsimp only [V0, bW, Rt]; ring
      have hZd : HasDerivAt (fun s => su2Z (fun j => β * (u.1 j + Rt s k j)))
          (∫ v : SU2, qdot v.1 bW * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j))) ∂su2Haar) t := by
        set Mv := Real.sqrt (qnormSq V0); set Mw := Real.sqrt (qnormSq bW)
        have hdot_le : ∀ (v : Fin 4 → ℝ) (z : SU2), |qdot z.1 v| ≤ Real.sqrt (qnormSq v) := fun v z =>
          (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le z.1 v)
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
          (F := fun s v => Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))))
          (F' := fun s v => qdot v.1 bW * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))))
          (bound := fun _ => Mw * Real.exp (Mv + (|t| + 1) * Mw)) (Metric.ball_mem_nhds t one_pos)
          (Eventually.of_forall fun s => (continuous_qdot_su2_sf _).rexp.aestronglyMeasurable)
          ((continuous_qdot_su2_sf _).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_qdot_su2_sf bW).mul (continuous_qdot_su2_sf _).rexp).aestronglyMeasurable
          (Eventually.of_forall fun v s hs => by
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have hs_le : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
            have hV_le : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) ≤ Mv + (|t| + 1) * Mw := by
              have hl : qdot v.1 (fun j => β * (u.1 j + Rt s k j)) = qdot v.1 V0 + s * qdot v.1 bW := by
                unfold qdot; simp_rw [hlin s]; ring
              rw [hl]
              have ha := (le_abs_self _).trans (hdot_le V0 v)
              have hb : s * qdot v.1 bW ≤ (|t| + 1) * Mw := (le_abs_self _).trans (by
                rw [abs_mul]; exact mul_le_mul hs_le (hdot_le bW v) (abs_nonneg _) (by positivity))
              linarith
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hdot_le bW v) (Real.exp_le_exp.mpr hV_le) (Real.exp_pos _).le (Real.sqrt_nonneg _))
          (integrable_const _)
          (Eventually.of_forall fun v s _ => by
            have hl : ∀ x, qdot v.1 (fun j => β * (u.1 j + Rt x k j)) = qdot v.1 V0 + x * qdot v.1 bW := fun x => by
              unfold qdot; simp_rw [hlin x]; ring
            have hfn : (fun x => Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt x k j)))) =
                fun x => Real.exp (qdot v.1 V0 + x * qdot v.1 bW) :=
              funext fun x => congrArg Real.exp (hl x)
            rw [hfn, hl s]
            have hd : HasDerivAt (fun x => qdot v.1 V0 + x * qdot v.1 bW) (qdot v.1 bW) s := by
              simpa using ((hasDerivAt_id s).mul_const (qdot v.1 bW)).const_add (qdot v.1 V0)
            simpa [mul_comm] using hd.exp)).2
      have hlog := hZd.log (su2Z_pos_local _).ne'
      convert hlog using 1
      dsimp only [hterm]; unfold su2Expect
      rw [show (fun v : SU2 => qdot v.1 bW * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j)))) =
            fun v => β * (qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt t k j)))) by
        funext v; unfold bW qdot; ring, MeasureTheory.integral_const_mul, mul_div_assoc]
    have hsum : HasDerivAt (fun s => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt s k j))))
        (∑ k : Fin 6, hterm t k u) t := by
      simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hk k
    exact hsum
  have hΨ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Ψ
      (su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)))) t := by
    intro t _
    have hZ_pos : 0 < su2TiltedZ (Φ t) := su2TiltedZ_pos (hΦ_cont t)
    set MΦ' : ℝ := ∑ k : Fin 6, β * Real.sqrt (qnormSq (W k))
    have hΦ'_bd : ∀ s u, |Φ' s u| ≤ MΦ' := fun s u => by
      dsimp only [Φ', MΦ']
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      dsimp only [hterm]; rw [abs_mul, abs_of_pos hβ_pos]
      refine mul_le_mul_of_nonneg_left ?_ hβ_pos.le
      unfold su2Expect; rw [abs_div, abs_of_pos (su2Z_pos_local _), div_le_iff₀ (su2Z_pos_local _)]
      calc |∫ v, qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar|
          ≤ ∫ v, |qdot v.1 (W k) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j)))| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ v, Real.sqrt (qnormSq (W k)) * Real.exp (qdot v.1 (fun j => β * (u.1 j + Rt s k j))) ∂su2Haar :=
            integral_mono
              (((continuous_qdot_su2_sf (W k)).mul (continuous_qdot_su2_sf _).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_qdot_su2_sf _).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun v => by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_right
                  ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _)).mpr (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le v.1 (W k)))
                  (Real.exp_pos _).le
        _ = Real.sqrt (qnormSq (W k)) * su2Z _ := MeasureTheory.integral_const_mul _ _
    obtain ⟨uΦ, _, huΦ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hΦ_cont t).abs.continuousOn
    have hdiff_gen : ∀ (h : SU2 → ℝ) (hh : Continuous h),
        HasDerivAt (fun s => ∫ u : SU2, h u * Real.exp (Φ s u) ∂su2Haar)
          (∫ u : SU2, h u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) t := by
      intro h hh
      obtain ⟨uh, _, huh⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.abs.continuousOn
      let B : ℝ := |h uh| * MΦ' * Real.exp (|Φ t uΦ| + MΦ')
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := su2Haar)
        (F := fun s u => h u * Real.exp (Φ s u))
        (F' := fun s u => h u * Φ' s u * Real.exp (Φ s u))
        (bound := fun _ => B) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hh.mul (hΦ_cont s).rexp).aestronglyMeasurable)
        ((hh.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hh.mul (hΦ'_cont t)).mul (hΦ_cont t).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hΦ_diff : |Φ s u - Φ t u| ≤ MΦ' * |s - t| := by
            have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := fun x => Φ x u) (f' := fun x => Φ' x u) (C := MΦ')
              (fun x _ => (hΦ_deriv x u).hasDerivWithinAt)
              (fun x _ => by rw [Real.norm_eq_abs]; exact hΦ'_bd x u)
              convex_univ (Set.mem_univ t) (Set.mem_univ s)
            simpa [Real.norm_eq_abs] using hmvt
          have hΦ_le : Φ s u ≤ |Φ t uΦ| + MΦ' := by
            have h1 : |Φ s u - Φ t u| ≤ MΦ' := hΦ_diff.trans (by nlinarith [show 0 ≤ MΦ' by dsimp only [MΦ']; positivity])
            have h2 := le_abs_self (Φ t u)
            have h3 : |Φ t u| ≤ |Φ t uΦ| := huΦ (Set.mem_univ u)
            linarith [(abs_le.mp h1).2, h2, h3]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (huh (Set.mem_univ u)) (hΦ'_bd s u) (abs_nonneg _) (abs_nonneg _))
            (Real.exp_le_exp.mpr hΦ_le) (Real.exp_pos _).le (by dsimp only [MΦ']; positivity))
        (integrable_const B)
        (Eventually.of_forall fun u s _ => by
          convert ((hΦ_deriv s u).exp).const_mul (h u) using 1; ring)).2
    have hnum_d := hdiff_gen g hg_cont
    have hden_d : HasDerivAt (fun s => su2TiltedZ (Φ s))
        (∫ u : SU2, Φ' t u * Real.exp (Φ t u) ∂su2Haar) t := by
      simpa [su2TiltedZ] using hdiff_gen (fun _ => 1) continuous_const
    have hquot := hnum_d.div hden_d hZ_pos.ne'
    change HasDerivAt ((fun s => ∫ u : SU2, g u * Real.exp (Φ s u) ∂su2Haar) / (fun s => su2TiltedZ (Φ s))) _ t
    convert hquot using 1
    set Z := su2TiltedZ (Φ t); set mg := su2TiltedExpect (Φ t) g; set mφ := su2TiltedExpect (Φ t) (Φ' t)
    have h1 : ∫ u, g u * Real.exp (Φ t u) ∂su2Haar = mg * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have h2 : ∫ u, Φ' t u * Real.exp (Φ t u) ∂su2Haar = mφ * Z := (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hexp : ∫ u, (g u - mg) * (Φ' t u - mφ) * Real.exp (Φ t u) ∂su2Haar =
        (∫ u, g u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mg * mφ * Z := by
      have hpt : (fun u : SU2 => (g u - mg) * (Φ' t u - mφ) * Real.exp (Φ t u)) =
          fun u => ((g u * Φ' t u * Real.exp (Φ t u) - mφ * (g u * Real.exp (Φ t u))) -
            mg * (Φ' t u * Real.exp (Φ t u))) + (mg * mφ) * Real.exp (Φ t u) := by funext u; ring
      have hi1 : Integrable (fun u : SU2 => g u * Φ' t u * Real.exp (Φ t u)) su2Haar :=
        ((hg_cont.mul (hΦ'_cont t)).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mφ * (g u * Real.exp (Φ t u))) su2Haar :=
        (continuous_const.mul (hg_cont.mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mg * (Φ' t u * Real.exp (Φ t u))) su2Haar :=
        (continuous_const.mul ((hΦ'_cont t).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mg * mφ) * Real.exp (Φ t u)) su2Haar :=
        (continuous_const.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => g u * Φ' t u * Real.exp (Φ t u) - mφ * (g u * Real.exp (Φ t u))) su2Haar :=
        hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => (g u * Φ' t u * Real.exp (Φ t u) - mφ * (g u * Real.exp (Φ t u))) -
          mg * (Φ' t u * Real.exp (Φ t u))) su2Haar := hi12.sub hi3
      rw [hpt, int_add_sf hi123 hi4, int_sub_sf hi12 hi3, int_sub_sf hi1 hi2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1, h2]
      change (∫ u, g u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) - mφ * (mg * Z) - mg * (mφ * Z) + mg * mφ * Z = _
      ring
    change (∫ u, (g u - mg) * (Φ' t u - mφ) * Real.exp (Φ t u) ∂su2Haar) / Z =
      ((∫ u, g u * Φ' t u * Real.exp (Φ t u) ∂su2Haar) * Z -
        (∫ u, g u * Real.exp (Φ t u) ∂su2Haar) * (∫ u, Φ' t u * Real.exp (Φ t u) ∂su2Haar)) / Z ^ 2
    rw [hexp, h1, h2]; field_simp [hZ_pos.ne']
  -- Step 2: Sharp Bhatia–Davis + B⁴ Beckmann + R-residual bound on |Ψ'(t)|!
  set S5 : ℝ := Real.sqrt (9 + 16 * β ^ 2)
  set E : ℝ := 150 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2)
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hE_le1 : E ≤ 1 := by
    have hS5_ge3 : 3 ≤ S5 := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
    have hden_ge : 96 ≤ (S5 + 3) * (1 + S5) ^ 2 := by nlinarith
    have hb2 : β ^ 2 ≤ 1 / 4 := by nlinarith
    have hnum_le : 150 * β ^ 4 ≤ 150 / 16 := by nlinarith [sq_nonneg β]
    dsimp only [E]; rw [div_le_one (by positivity)]; linarith
  have hΨ'_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)))‖ ≤
      C_slot * ∑ k : Fin 6, Real.sqrt (qnormSq (W k)) := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hZ_pos : 0 < su2TiltedZ (Φ t) := su2TiltedZ_pos (hΦ_cont t)
    let s0 : Fin 6 → ℝ := fun k => β ^ 2 * (1 + qnormSq (Rt t k))
    let c_t : ℝ := ∑ k : Fin 6, psiSU2 (s0 k)
    let V_t : Fin 4 → ℝ := fun j => ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * Rt t k j
    let δ_k : Fin 6 → SU2 → ℝ := fun k u =>
      psiSU2 (qnormSq (fun j => β * (u.1 j + Rt t k j))) - psiSU2 (s0 k) -
        psiSU2' (s0 k) * (qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k)
    let δ_t : SU2 → ℝ := fun u => ∑ k : Fin 6, δ_k k u
    have hdec : ∀ u : SU2, Φ t u = c_t + qdot u.1 V_t + δ_t u := fun u => by
      have hterm_eq : ∀ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + Rt t k j))) =
          psiSU2 (s0 k) + (2 * β ^ 2 * psiSU2' (s0 k)) * qdot u.1 (Rt t k) + δ_k k u := fun k => by
        rw [log_su2Z_eq_psiSU2]
        have hs_diff : qnormSq (fun j => β * (u.1 j + Rt t k j)) - s0 k = 2 * β ^ 2 * qdot u.1 (Rt t k) := by
          dsimp only [s0]; have hu := u.2; unfold qnormSq qdot; linear_combination β ^ 2 * hu
        dsimp only [δ_k]; rw [hs_diff]; ring
      dsimp only [Φ, c_t, V_t, δ_t]
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      have hq : qdot u.1 (fun j => ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * Rt t k j) =
          ∑ k : Fin 6, (2 * β ^ 2 * psiSU2' (s0 k)) * qdot u.1 (Rt t k) := by
        unfold qdot; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hq]
    have hδ_cont : Continuous δ_t := by
      have h1 : δ_t = fun u => Φ t u - c_t - qdot u.1 V_t := funext fun u => by linarith [hdec u]
      rw [h1]; exact ((hΦ_cont t).sub continuous_const).sub (continuous_qdot_su2_sf V_t)
    have hδ_bd : ∀ u : SU2, -E ≤ δ_t u ∧ δ_t u ≤ 0 := fun u => by
      have hk_bd : ∀ k : Fin 6, -(25 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2)) ≤ δ_k k u ∧ δ_k k u ≤ 0 :=
        fun k => psiSU2_tangent_sandwich_sharp_R5 hβ_pos hβ_le (Rt t k) (hRt_bd t ht k) u
      dsimp only [δ_t]
      refine ⟨?_, Finset.sum_nonpos fun k _ => (hk_bd k).2⟩
      calc -E = ∑ _k : Fin 6, -(25 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2)) := by dsimp only [E]; simp; ring
        _ ≤ ∑ k : Fin 6, δ_k k u := Finset.sum_le_sum fun k _ => (hk_bd k).1
    have hHS_poinc : ∀ (G : SU2 → ℝ) (L : ℝ), Continuous G → 0 ≤ L →
        (∀ u w : SU2, |G u - G w| ≤ L * su2ChordDist u w) →
        su2TiltedVar (Φ t) G ≤ (1 / 3 : ℝ) * Real.exp E * L ^ 2 := by
      intro G L hG hL_nn hG_lip
      have h1 := holley_stroock_su2Var_le c_t (-E) 0 V_t (hΦ_cont t) hG hdec hδ_bd
      have h2 := su2_vmf_poincare_three_lip_scaled V_t hL_nn hG_lip
      rw [zero_sub, neg_neg] at h1
      calc su2TiltedVar (Φ t) G ≤ Real.exp E * su2Var V_t G := h1
        _ ≤ Real.exp E * ((1 / 3 : ℝ) * L ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (1 / 3 : ℝ) * Real.exp E * L ^ 2 := by ring
    -- Split Cov_Φ(g, Φ') = ∑_k Cov_Φ(g, hterm t k)
    have hcov_sum : su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
          (Φ' t u - su2TiltedExpect (Φ t) (Φ' t))) =
        ∑ k : Fin 6, su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
          (hterm t k u - su2TiltedExpect (Φ t) (hterm t k))) := by
      have hm_sum : su2TiltedExpect (Φ t) (Φ' t) = ∑ k : Fin 6, su2TiltedExpect (Φ t) (hterm t k) := by
        unfold su2TiltedExpect; rw [← Finset.sum_div]; congr 1
        dsimp only [Φ']; simp_rw [Finset.sum_mul]
        exact integral_finset_sum_dp Finset.univ fun k _ =>
          ((hterm_cont t k).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt : (fun u : SU2 => (g u - su2TiltedExpect (Φ t) g) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)) * Real.exp (Φ t u)) =
          fun u => ∑ k : Fin 6, (g u - su2TiltedExpect (Φ t) g) * (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)) * Real.exp (Φ t u) := by
        funext u; rw [hm_sum]; dsimp only [Φ']; rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      change (∫ u, (g u - su2TiltedExpect (Φ t) g) * (Φ' t u - su2TiltedExpect (Φ t) (Φ' t)) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) =
        ∑ k : Fin 6, (∫ u, (g u - su2TiltedExpect (Φ t) g) * (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)
      rw [← Finset.sum_div]; congr 1; rw [hpt]
      exact integral_finset_sum_dp Finset.univ fun k _ =>
        (((hg_cont.sub continuous_const).mul ((hterm_cont t k).sub continuous_const)).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    -- Per-slot bound: decompose hterm t k = (β² * lamMid) * qdot u (W k) + r_k(u)
    have hcov_k : ∀ k : Fin 6,
        |su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
          (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))| ≤
        C_slot * Real.sqrt (qnormSq (W k)) := by
      intro k
      set rR : ℝ := Real.sqrt (qnormSq (Rt t k))
      have hrR_mem : rR ∈ Icc (0 : ℝ) 5 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hRt_bd t ht k]⟩⟩
      set lamHi := su2LMax (β * max 0 (rR - 1))
      set lamLo := su2CMin (β * (rR + 1))
      set lamMid := (lamHi + lamLo) / 2
      set lamRad := (lamHi - lamLo) / 2
      have hβrR_le3 : β * (rR + 1) ≤ 3 := by nlinarith [hrR_mem.1, hrR_mem.2]
      have hβrR_nn : 0 ≤ β * (rR + 1) := by have := hrR_mem.1; positivity
      have hlamLo_nn : 0 ≤ lamLo := by
        dsimp only [lamLo, su2CMin]
        have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ 7 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
        exact div_nonneg (by linarith) (by positivity)
      have hlamLo_le_hi : lamLo ≤ lamHi := by
        have hS1 : 3 ≤ Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2) :=
          (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
        have hS2 : Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2) ≤ Real.sqrt (9 + (β * (rR + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have h1 : max 0 (rR - 1) ≤ rR + 1 := max_le (by linarith [hrR_mem.1]) (by linarith)
            have h2 : 0 ≤ max 0 (rR - 1) := le_max_left _ _
            have h3 : β * max 0 (rR - 1) ≤ β * (rR + 1) := mul_le_mul_of_nonneg_left h1 hβ_pos.le
            have h4 : 0 ≤ β * max 0 (rR - 1) := mul_nonneg hβ_pos.le h2
            nlinarith)
        dsimp only [lamLo, lamHi, su2CMin, su2LMax]
        set S1 := Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2)
        set S2 := Real.sqrt (9 + (β * (rR + 1)) ^ 2)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (7 - S2) * (1 + S1) ≤ (7 - S2) * (1 + S2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by
            have : S2 ≤ 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
            linarith)
        nlinarith [sq_nonneg (S2 - 3)]
      have hlamMid_nn : 0 ≤ lamMid := by dsimp only [lamMid]; linarith
      have hlamRad_nn : 0 ≤ lamRad := by dsimp only [lamRad]; linarith
      let lin : SU2 → ℝ := fun u => (β ^ 2 * lamMid) * qdot u.1 (W k)
      let res : SU2 → ℝ := fun u => hterm t k u - lin u
      have hlin_cont : Continuous lin := continuous_const.mul (continuous_qdot_su2_sf (W k))
      have hres_cont : Continuous res := (hterm_cont t k).sub hlin_cont
      have hsplit : su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
            (hterm t k u - su2TiltedExpect (Φ t) (hterm t k))) =
          (β ^ 2 * lamMid) * su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
            (qdot u.1 (W k) - su2TiltedExpect (Φ t) (fun v => qdot v.1 (W k)))) +
          su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
            (res u - su2TiltedExpect (Φ t) res)) := by
        have hmean_lin : su2TiltedExpect (Φ t) lin = (β ^ 2 * lamMid) * su2TiltedExpect (Φ t) (fun v => qdot v.1 (W k)) := by
          unfold su2TiltedExpect lin
          rw [show (fun u : SU2 => β ^ 2 * lamMid * qdot u.1 (W k) * Real.exp (Φ t u)) =
                fun u => (β ^ 2 * lamMid) * (qdot u.1 (W k) * Real.exp (Φ t u)) by funext u; ring,
            MeasureTheory.integral_const_mul, mul_div_assoc]
        have hmean_sum : su2TiltedExpect (Φ t) (hterm t k) = su2TiltedExpect (Φ t) lin + su2TiltedExpect (Φ t) res := by
          unfold su2TiltedExpect
          rw [← add_div]; congr 1
          rw [← int_add_sf
            (f := fun u => lin u * Real.exp (Φ t u)) (g := fun u => res u * Real.exp (Φ t u))
            ((hlin_cont.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hres_cont.mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
          congr 1; funext u; dsimp only [res]; ring
        set mg := su2TiltedExpect (Φ t) g
        set mH := su2TiltedExpect (Φ t) (hterm t k)
        set mW := su2TiltedExpect (Φ t) (fun v => qdot v.1 (W k))
        set mR := su2TiltedExpect (Φ t) res
        change (∫ u, (g u - mg) * (hterm t k u - mH) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) =
          (β ^ 2 * lamMid) * ((∫ u, (g u - mg) * (qdot u.1 (W k) - mW) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
          (∫ u, (g u - mg) * (res u - mR) * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)
        rw [← mul_div_assoc, ← add_div]; congr 1
        rw [← MeasureTheory.integral_const_mul, ← int_add_sf
          (f := fun u => (β ^ 2 * lamMid) * ((g u - mg) * (qdot u.1 (W k) - mW) * Real.exp (Φ t u)))
          (g := fun u => (g u - mg) * (res u - mR) * Real.exp (Φ t u))
          ((continuous_const.mul (((hg_cont.sub continuous_const).mul ((continuous_qdot_su2_sf (W k)).sub continuous_const)).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((((hg_cont.sub continuous_const).mul (hres_cont.sub continuous_const)).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        congr 1; funext u
        have hrew : hterm t k u - mH = (β ^ 2 * lamMid) * (qdot u.1 (W k) - mW) + (res u - mR) := by
          have : mH = (β ^ 2 * lamMid) * mW + mR := by dsimp only [mH, mW, mR]; rw [hmean_sum, hmean_lin]
          dsimp only [res, lin]; linarith
        rw [hrew]; ring
      -- Bound 1: Linear term via Bhatia–Davis + B⁴ Beckmann!
      have hlin_bd : |su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
            (qdot u.1 (W k) - su2TiltedExpect (Φ t) (fun v => qdot v.1 (W k))))| ≤
          ((Real.exp E + 1) / 8 + (Real.exp E - 1) / (4 * Real.sqrt 3)) * Real.sqrt (qnormSq (W k)) := by
        have hA := su2_boltzmann_chordal_cov_le_quarter V_t (W k) hg
        have hB : Real.sqrt (su2Var V_t g * su2Var V_t (fun u => qdot u.1 (W k))) ≤
            (1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (W k)) := by
          have hv1 : su2Var V_t g ≤ 1 / 3 := su2_vmf_poincare_three_lip V_t hg
          have hv2 : su2Var V_t (fun u => qdot u.1 (W k)) ≤ (1 / 4 : ℝ) * qnormSq (W k) :=
            su2_boltzmann_directional_var_le_quarter V_t (W k)
          have hZV := su2Z_pos_local V_t
          have hv2_nn : 0 ≤ su2Var V_t (fun u => qdot u.1 (W k)) :=
            div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZV.le
          have hprod := mul_le_mul hv1 hv2 hv2_nn (by norm_num)
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt (qnormSq_nonneg _)]
          linarith
        have hAB : (1 - Real.exp (-E)) * ((1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (W k))) ≤
            (1 + Real.exp (-E)) * ((1 / 4 : ℝ) * Real.sqrt (qnormSq (W k))) := by
          have hm_ge : (1 / 3 : ℝ) ≤ Real.exp (-E) := by
            have he1 : Real.exp E ≤ 3 := (Real.exp_le_exp.mpr hE_le1).trans (by linarith [Real.exp_one_lt_d9])
            rw [Real.exp_neg]; exact (one_div_le_one_div_of_le (Real.exp_pos E) he1).trans (by rw [one_div])
          have hs3 : (3 : ℝ) ≤ 2 * Real.sqrt 3 := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
          have hinv : 1 / (2 * Real.sqrt 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs3
          have h1 : (1 - Real.exp (-E)) * (1 / (2 * Real.sqrt 3)) ≤ (1 + Real.exp (-E)) * (1 / 4) := by
            nlinarith [Real.exp_le_one_iff.mpr (by linarith : -E ≤ 0)]
          nlinarith [Real.sqrt_nonneg (qnormSq (W k))]
        have hbd := bhatia_davis_cov_bound c_t E ((1 / 4 : ℝ) * Real.sqrt (qnormSq (W k)))
          ((1 / (2 * Real.sqrt 3)) * Real.sqrt (qnormSq (W k))) V_t hE_nn (hΦ_cont t) hδ_cont
          hg_cont (continuous_qdot_su2_sf (W k)) hdec hδ_bd hA hB hAB
        calc _ ≤ _ := hbd
          _ = ((Real.exp E + 1) / 8 + (Real.exp E - 1) / (4 * Real.sqrt 3)) * Real.sqrt (qnormSq (W k)) := by ring
      -- Bound 2: Residual term via Holley–Stroock + su2_slot_residual_chordal_lip!
      have hres_bd : |su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
            (res u - su2TiltedExpect (Φ t) res))| ≤
          (1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k))) := by
        have hres_lip : ∀ u w : SU2, |res u - res w| ≤ (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k))) * su2ChordDist u w := by
          intro u w
          have hβR : β * (rR + 1) ≤ 18 / 5 := by nlinarith [hrR_mem.1, hrR_mem.2]
          simpa only [res, hterm, lin, abs_sub_comm] using
            su2_slot_residual_chordal_lip hβ_pos (Rt t k) (W k) hβR w u
        have hv1 : su2TiltedVar (Φ t) g ≤ (1 / 3 : ℝ) * Real.exp E := by
          simpa using hHS_poinc g 1 hg_cont zero_le_one (fun u w => by simpa using hg u w)
        have hv2 : su2TiltedVar (Φ t) res ≤
            (1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k))) ^ 2 :=
          hHS_poinc res _ hres_cont (by positivity) hres_lip
        -- Cauchy–Schwarz under Φ t
        have hcs : (su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) * (res u - su2TiltedExpect (Φ t) res))) ^ 2 ≤
            su2TiltedVar (Φ t) g * su2TiltedVar (Φ t) res := by
          set A : SU2 → ℝ := fun u => g u - su2TiltedExpect (Φ t) g
          set B : SU2 → ℝ := fun u => res u - su2TiltedExpect (Φ t) res
          have hA_cont : Continuous A := hg_cont.sub continuous_const
          have hB_cont : Continuous B := hres_cont.sub continuous_const
          have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * su2TiltedVar (Φ t) g +
              2 * s * su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) res := fun s => by
            have hnn : 0 ≤ su2TiltedExpect (Φ t) (fun u => (s * A u + B u) ^ 2) :=
              div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
            have hpt : (fun u : SU2 => (s * A u + B u) ^ 2 * Real.exp (Φ t u)) =
                fun u => (s ^ 2 * (A u ^ 2 * Real.exp (Φ t u)) + 2 * s * (A u * B u * Real.exp (Φ t u))) +
                  B u ^ 2 * Real.exp (Φ t u) := by funext u; ring
            have hi1 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (Φ t u))) su2Haar :=
              (continuous_const.mul ((hA_cont.pow 2).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have hi2 : Integrable (fun u : SU2 => 2 * s * (A u * B u * Real.exp (Φ t u))) su2Haar :=
              (continuous_const.mul ((hA_cont.mul hB_cont).mul (hΦ_cont t).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have hi3 : Integrable (fun u : SU2 => B u ^ 2 * Real.exp (Φ t u)) su2Haar :=
              ((hB_cont.pow 2).mul (hΦ_cont t).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            unfold su2TiltedVar su2TiltedExpect at hnn ⊢
            have hi12 : Integrable (fun u : SU2 => s ^ 2 * (A u ^ 2 * Real.exp (Φ t u)) +
                2 * s * (A u * B u * Real.exp (Φ t u))) su2Haar := hi1.add hi2
            rw [hpt, int_add_sf hi12 hi3, int_add_sf hi1 hi2,
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
            have hrew : (s ^ 2 * (∫ u, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) +
                2 * s * (∫ u, A u * B u * Real.exp (Φ t u) ∂su2Haar) +
                ∫ u, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) =
                s ^ 2 * ((∫ u, A u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
                2 * s * ((∫ u, A u * B u * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t)) +
                (∫ u, B u ^ 2 * Real.exp (Φ t u) ∂su2Haar) / su2TiltedZ (Φ t) := by ring
            linarith
          by_cases hA0 : su2TiltedVar (Φ t) g = 0
          · have hlin : ∀ s : ℝ, 0 ≤ 2 * s * su2TiltedExpect (Φ t) (fun u => A u * B u) +
                su2TiltedVar (Φ t) res := fun s => by simpa [hA0] using hquad s
            have hzero : su2TiltedExpect (Φ t) (fun u => A u * B u) = 0 := by
              by_contra hne
              have := hlin (-(su2TiltedVar (Φ t) res + 1) / (2 * su2TiltedExpect (Φ t) (fun u => A u * B u)))
              have hrew : 2 * (-(su2TiltedVar (Φ t) res + 1) / (2 * su2TiltedExpect (Φ t) (fun u => A u * B u))) *
                  su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) res = -1 := by
                field_simp [hne]; ring
              linarith
            rw [hzero, hA0]; norm_num
          · have hApos : 0 < su2TiltedVar (Φ t) g :=
              lt_of_le_of_ne (div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le) (Ne.symm hA0)
            have hmin := hquad (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) g)
            have hrew : (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) g) ^ 2 * su2TiltedVar (Φ t) g +
                2 * (-su2TiltedExpect (Φ t) (fun u => A u * B u) / su2TiltedVar (Φ t) g) *
                  su2TiltedExpect (Φ t) (fun u => A u * B u) + su2TiltedVar (Φ t) res =
                (su2TiltedVar (Φ t) g * su2TiltedVar (Φ t) res -
                  su2TiltedExpect (Φ t) (fun u => A u * B u) ^ 2) / su2TiltedVar (Φ t) g := by
              field_simp [hApos.ne']; ring
            rw [hrew, div_nonneg_iff] at hmin
            rcases hmin with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
        have hv2_nn : 0 ≤ su2TiltedVar (Φ t) res :=
          div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
        have hsq : (su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) * (res u - su2TiltedExpect (Φ t) res))) ^ 2 ≤
            ((1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k)))) ^ 2 := by
          have hprod := mul_le_mul hv1 hv2 hv2_nn (by positivity)
          linarith [show (1 / 3 : ℝ) * Real.exp E *
              ((1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k))) ^ 2) =
            ((1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k)))) ^ 2 by ring]
        have hbd_nn : 0 ≤ (1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k))) := by positivity
        have hsq' : |su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) * (res u - su2TiltedExpect (Φ t) res))| ^ 2 ≤
            ((1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k)))) ^ 2 := by
          rw [sq_abs]; exact hsq
        nlinarith [abs_nonneg (su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) * (res u - su2TiltedExpect (Φ t) res))), hbd_nn]
      -- Combine linear + residual = slotCoeffBD β rR * √(qnormSq (W k)) ≤ C_slot * √(qnormSq (W k))
      rw [hsplit]
      calc _ ≤ |(β ^ 2 * lamMid) * su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
              (qdot u.1 (W k) - su2TiltedExpect (Φ t) (fun v => qdot v.1 (W k))))| +
            |su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
              (res u - su2TiltedExpect (Φ t) res))| := abs_add_le _ _
        _ ≤ (β ^ 2 * lamMid) * (((Real.exp E + 1) / 8 + (Real.exp E - 1) / (4 * Real.sqrt 3)) * Real.sqrt (qnormSq (W k))) +
            (1 / 3 : ℝ) * Real.exp E * (β ^ 2 * lamRad * Real.sqrt (qnormSq (W k))) := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg β) hlamMid_nn)]
            exact add_le_add (mul_le_mul_of_nonneg_left hlin_bd (mul_nonneg (sq_nonneg β) hlamMid_nn)) hres_bd
        _ = slotCoeffBD β rR * Real.sqrt (qnormSq (W k)) := by
            unfold slotCoeffBD; dsimp only [S5, E, lamMid, lamRad, lamHi, lamLo]; ring
        _ ≤ C_slot * Real.sqrt (qnormSq (W k)) :=
            mul_le_mul_of_nonneg_right (hC_slot rR hrR_mem) (Real.sqrt_nonneg _)
    rw [hcov_sum]
    calc |∑ k : Fin 6, su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
            (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))|
        ≤ ∑ k : Fin 6, |su2TiltedExpect (Φ t) (fun u => (g u - su2TiltedExpect (Φ t) g) *
            (hterm t k u - su2TiltedExpect (Φ t) (hterm t k)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 6, C_slot * Real.sqrt (qnormSq (W k)) := Finset.sum_le_sum fun k _ => hcov_k k
      _ = C_slot * ∑ k : Fin 6, Real.sqrt (qnormSq (W k)) := (Finset.mul_sum _ _ _).symm
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hΨ_deriv t ht).hasDerivWithinAt) hΨ'_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hΨ1, hΨ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-! ### Exact Closed-Form Double-Root Quartic Certificates (`β ≤ 41/100` at `W = 90` & `β ≤ 3/8` at `W = 869/8`) -/

/-- Elementary Taylor-reciprocal upper bound `exp x ≤ 1 / (1 - x + x²/2 - x³/6)` for `0 ≤ x` with
positive denominator! -/
private lemma exp_le_inv_cubic {x : ℝ} (hx : 0 ≤ x) (hden : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6) :
    Real.exp x ≤ 1 / (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
  have h1 : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
    let h : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2)
    have hh_d : ∀ t : ℝ, HasDerivAt h (-Real.exp (-t) + (1 - t)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have hb1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using (hasDerivAt_id t).pow 2
          convert hb1.div_const 2 using 1; ring
        exact ha.add hb
      convert h1.sub h2 using 1; ring
    have hh_le0 : ∀ t ≥ 0, h t ≤ 0 := fun t ht => by
      have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
        (fun s _ => (hh_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hh_d s).differentiableAt.differentiableWithinAt)
        (fun s _ => by
          rw [(hh_d s).deriv]
          have := Real.add_one_le_exp (-s)
          linarith)
      have h0 : h 0 = 0 := by dsimp only [h]; norm_num
      linarith [hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht]
    let g : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
    have hg_d : ∀ t : ℝ, HasDerivAt g (-h t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
        have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have hb1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using (hasDerivAt_id t).pow 2
          convert hb1.div_const 2 using 1; ring
        have hc : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          have hc1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using (hasDerivAt_id t).pow 3
          convert hc1.div_const 6 using 1; ring
        exact (ha.add hb).sub hc
      convert h1.sub h2 using 1; dsimp only [h]; ring
    have hg_mono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
      (fun s _ => (hg_d s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hg_d s).deriv]
        have hs0 : 0 ≤ s := interior_subset hs
        linarith [hh_le0 s hs0])
    have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
    have hgx := hg_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
    dsimp only [g] at hgx hg0; linarith
  have hinv := one_div_le_one_div_of_le hden h1
  rwa [Real.exp_neg, one_div, inv_inv] at hinv

/-- Exact double-root quartic upper bound on `su2LMax x`:
`su2LMax x ≤ 1 / 4 - x² / 96 + (5 / 6912) * x⁴` for ALL `x : ℝ`! -/
private lemma su2LMax_le_quartic (x : ℝ) :
    su2LMax x ≤ 1 / 4 - x ^ 2 / 96 + (5 / 6912 : ℝ) * x ^ 4 := by
  unfold su2LMax
  set S : ℝ := Real.sqrt (9 + x ^ 2)
  have hS3 : 3 ≤ S := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have hS2 : S ^ 2 = 9 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hx2 : x ^ 2 = S ^ 2 - 9 := by linarith
  have h1S : 0 < 1 + S := by linarith
  rw [div_le_iff₀ h1S]
  have hid : (1 / 4 - (S ^ 2 - 9) / 96 + (5 / 6912 : ℝ) * (S ^ 2 - 9) ^ 2) * (1 + S) - 1 =
      (S - 3) ^ 3 * (5 * S ^ 2 + 50 * S + 153) / 6912 := by ring
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
  have hS3_nn : 0 ≤ S - 3 := by linarith
  have hnn : 0 ≤ (S - 3) ^ 3 * (5 * S ^ 2 + 50 * S + 153) / 6912 := by positivity
  linarith

/-- Exact double-root quartic lower bound on `su2CMin y`:
for any `S_hi ≥ 3` and `y` with `√(9 + y²) ≤ S_hi`,
`1 / 4 - y² / 32 + d_c * y⁴ ≤ su2CMin y` where `d_c = (S_hi² + 8 * S_hi + 23) / (32 * (S_hi + 3)² * (1 + S_hi)²)`. -/
private lemma su2CMin_ge_quartic {S_hi y : ℝ} (hShi : 3 ≤ S_hi)
    (hy : Real.sqrt (9 + y ^ 2) ≤ S_hi) :
    1 / 4 - y ^ 2 / 32 +
      ((S_hi ^ 2 + 8 * S_hi + 23) / (32 * (S_hi + 3) ^ 2 * (1 + S_hi) ^ 2)) * y ^ 4 ≤ su2CMin y := by
  unfold su2CMin
  set S : ℝ := Real.sqrt (9 + y ^ 2)
  have hS3 : 3 ≤ S := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have hS2 : S ^ 2 = 9 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hy2 : y ^ 2 = S ^ 2 - 9 := by linarith
  have h1S : 0 < 1 + S := by linarith
  have hS_ex : (7 - S) / (1 + S) ^ 2 - (1 / 4 - y ^ 2 / 32) =
      (S ^ 2 + 8 * S + 23) / (32 * (S + 3) ^ 2 * (1 + S) ^ 2) * y ^ 4 := by
    have hS3p : 0 < S + 3 := by linarith
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]
    field_simp [h1S.ne', hS3p.ne']; ring
  -- Clean 3-line decomposition: (S² + 8S + 23) / ((S+3)²(1+S)²) = 1/(S+3)² + 6/((S+3)²(1+S)) + 16/((S+3)²(1+S)²)
  have hmono' : (S_hi ^ 2 + 8 * S_hi + 23) / (32 * (S_hi + 3) ^ 2 * (1 + S_hi) ^ 2) ≤
      (S ^ 2 + 8 * S + 23) / (32 * (S + 3) ^ 2 * (1 + S) ^ 2) := by
    have hdecomp : ∀ t : ℝ, 0 < t → (t ^ 2 + 8 * t + 23) / (32 * (t + 3) ^ 2 * (1 + t) ^ 2) =
        (1 / 32 : ℝ) * (1 / (t + 3) ^ 2 + 6 / ((t + 3) ^ 2 * (1 + t)) + 16 / ((t + 3) ^ 2 * (1 + t) ^ 2)) := fun t ht => by
      have h1 : 0 < t + 3 := by linarith
      have h2 : 0 < 1 + t := by linarith
      field_simp [h1.ne', h2.ne']; ring
    rw [hdecomp S_hi (by linarith), hdecomp S (by linarith)]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
    · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity))
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hmono' (show 0 ≤ y ^ 4 by positivity)
  linarith

/-- **Exact Closed-Form Contraction Certificate at `β ≤ 3 / 8` and Weighted Row Sum `W = 869 / 8`!**
Proves `∃ C_slot > 0, (∀ rR ∈ [0, 5], slotCoeffBD β rR ≤ C_slot) ∧ (869 / 8) * C_slot < 1`
for EVERY `0 < β ≤ 3 / 8` (pure `nlinarith` / `norm_num`, ZERO `native_decide`!). -/
theorem bhatia_davis_cert_periodic_3_8 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 3 / 8) :
    ∃ C_slot : ℝ, 0 < C_slot ∧ (∀ rR ∈ Icc (0 : ℝ) 5, slotCoeffBD β rR ≤ C_slot) ∧
      (869 / 8 : ℝ) * C_slot < 1 := by
  set C_slot : ℝ := 8 / 869 - 1 / 100000
  refine ⟨C_slot, by dsimp only [C_slot]; norm_num, fun rR hrR => ?_, by dsimp only [C_slot]; norm_num⟩
  set s : ℝ := β ^ 2
  set s_max : ℝ := (3 / 8 : ℝ) ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos hβ_pos
  have hs_le : s ≤ s_max := by dsimp only [s, s_max]; nlinarith
  set S5 : ℝ := Real.sqrt (9 + 16 * β ^ 2)
  set E : ℝ := 150 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2)
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hE_hi : E ≤ 150 * s_max ^ 2 / ((3354 / 1000 + 3) * (1 + 3354 / 1000) ^ 2) := by
    have hS5_lo : (3354 / 1000 : ℝ) ≤ Real.sqrt (9 + 16 * s_max) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by dsimp only [s_max]; norm_num)
    let Sf : ℝ → ℝ := fun t => Real.sqrt (9 + 16 * t)
    let Ef : ℝ → ℝ := fun t => 150 * t ^ 2 / ((Sf t + 3) * (1 + Sf t) ^ 2)
    have hEf_mono : Ef s ≤ Ef s_max := by
      have hderiv : ∀ t ∈ Icc (0 : ℝ) s_max, HasDerivAt Ef
          (150 * t * (2 * Sf t * (Sf t + 3) * (1 + Sf t) - 8 * t * (3 * Sf t + 7)) /
            (Sf t * (Sf t + 3) ^ 2 * (1 + Sf t) ^ 3)) t := by
        intro t ht
        have hpos_in : 0 < 9 + 16 * t := by linarith [ht.1]
        have hSt_pos : 0 < Sf t := Real.sqrt_pos.mpr hpos_in
        have hS_d : HasDerivAt Sf (8 / Sf t) t := by
          have hi : HasDerivAt (fun x : ℝ => 9 + 16 * x) 16 t := by
            simpa using ((hasDerivAt_id t).const_mul 16).const_add 9
          convert (Real.hasDerivAt_sqrt hpos_in.ne').comp t hi using 1
          field_simp [hSt_pos.ne']
        have hden_d : HasDerivAt (fun x => (Sf x + 3) * (1 + Sf x) ^ 2)
            ((3 * Sf t + 7) * (1 + Sf t) * (8 / Sf t)) t := by
          convert (hS_d.add_const 3).mul ((hS_d.const_add 1).pow 2) using 1; norm_num; ring
        have hnum_d : HasDerivAt (fun x : ℝ => 150 * x ^ 2) (300 * t) t := by
          have h1 := ((hasDerivAt_id t).pow 2).const_mul (150 : ℝ)
          convert h1 using 1; norm_num; ring
        have hden_pos : 0 < (Sf t + 3) * (1 + Sf t) ^ 2 := by positivity
        convert hnum_d.div hden_d hden_pos.ne' using 1
        have h1S : 0 < 1 + Sf t := by linarith
        have hS3 : 0 < Sf t + 3 := by linarith
        field_simp [hSt_pos.ne', h1S.ne', hS3.ne']
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s_max)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          rw [interior_Icc] at ht
          have hS3 : 3 ≤ Sf t := (Real.le_sqrt (by norm_num) (by linarith [ht.1])).mpr (by linarith [ht.1])
          have ht_le : t ≤ 1 / 4 := ht.2.le.trans (by dsimp only [s_max]; norm_num)
          have hnum : 0 ≤ 2 * Sf t * (Sf t + 3) * (1 + Sf t) - 8 * t * (3 * Sf t + 7) := by
            have h1 : 8 * t * (3 * Sf t + 7) ≤ 2 * (3 * Sf t + 7) := by nlinarith
            have h2 : 2 * Sf t * (Sf t + 3) * (1 + Sf t) - 2 * (3 * Sf t + 7) =
                (Sf t - 3) * (2 * Sf t ^ 2 + 14 * Sf t + 42) + 112 := by ring
            nlinarith
          have hden : 0 < Sf t * (Sf t + 3) ^ 2 * (1 + Sf t) ^ 3 := by positivity
          exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1.le) hnum) hden.le)
      exact hm ⟨hs_pos.le, hs_le⟩ ⟨by dsimp only [s_max]; norm_num, le_rfl⟩ hs_le
    have hEq : E = Ef s := by dsimp only [E, Ef, Sf, S5, s]; ring
    rw [hEq]
    refine hEf_mono.trans ?_
    dsimp only [Ef, Sf]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity))
  set eE_hi : ℝ := 10250 / 10000
  have heE_le : Real.exp E ≤ eE_hi := by
    have hE_up : E ≤ 2463 / 100000 := hE_hi.trans (by dsimp only [s_max]; norm_num)
    have h1 : Real.exp E ≤ Real.exp (2463 / 100000) := Real.exp_le_exp.mpr hE_up
    have h2 := exp_le_inv_cubic (x := 2463 / 100000) (by norm_num) (by norm_num)
    have h3 : 1 / (1 - (2463 / 100000 : ℝ) + (2463 / 100000) ^ 2 / 2 - (2463 / 100000) ^ 3 / 6) ≤ eE_hi := by
      dsimp only [eE_hi]; norm_num
    linarith
  set s3_hi : ℝ := 14434 / 100000
  have hs3_le : 1 / (4 * Real.sqrt 3) ≤ s3_hi := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (1 : ℝ) ^ 2 ≤ (s3_hi * (4 * Real.sqrt 3)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; dsimp only [s3_hi]; norm_num
    nlinarith [show 0 ≤ s3_hi * (4 * Real.sqrt 3) by dsimp only [s3_hi]; positivity]
  set A_c : ℝ := (eE_hi + 1) / 8 + (eE_hi - 1) * s3_hi
  set B_c : ℝ := eE_hi / 3
  set p_c : ℝ := (A_c + B_c) / 2
  set q_c : ℝ := (B_c - A_c) / 2
  have hp_val : p_c = 3590401 / 12000000 := by dsimp only [p_c, A_c, B_c, eE_hi, s3_hi]; norm_num
  have hq_val : q_c = 509599 / 12000000 := by dsimp only [q_c, A_c, B_c, eE_hi, s3_hi]; norm_num
  have hstep1 : slotCoeffBD β rR ≤ s * (p_c * su2LMax (β * max 0 (rR - 1)) - q_c * su2CMin (β * (rR + 1))) := by
    unfold slotCoeffBD
    set eE := Real.exp E
    set lamHi := su2LMax (β * max 0 (rR - 1))
    set lamLo := su2CMin (β * (rR + 1))
    have hβrR_le3 : β * (rR + 1) ≤ 3 := by nlinarith [hrR.1, hrR.2]
    have hβrR_nn : 0 ≤ β * (rR + 1) := by have := hrR.1; positivity
    have hlamHi_ge : lamLo ≤ lamHi := by
      have hS1 : 3 ≤ Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
      have hS2 : Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2) ≤ Real.sqrt (9 + (β * (rR + 1)) ^ 2) :=
        Real.sqrt_le_sqrt (by
          have h1 : max 0 (rR - 1) ≤ rR + 1 := max_le (by linarith [hrR.1]) (by linarith)
          have h2 : 0 ≤ max 0 (rR - 1) := le_max_left _ _
          have h3 : β * max 0 (rR - 1) ≤ β * (rR + 1) := mul_le_mul_of_nonneg_left h1 hβ_pos.le
          have h4 : 0 ≤ β * max 0 (rR - 1) := mul_nonneg hβ_pos.le h2
          nlinarith)
      dsimp only [lamLo, lamHi, su2CMin, su2LMax]
      set S1 := Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2)
      set S2 := Real.sqrt (9 + (β * (rR + 1)) ^ 2)
      have hS2_le7 : S2 ≤ 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (7 - S2) * (1 + S1) ≤ (7 - S2) * (1 + S2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [sq_nonneg (S2 - 3)]
    have hlamLo_nn : 0 ≤ lamLo := by
      dsimp only [lamLo, su2CMin]
      have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ 7 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      exact div_nonneg (by linarith) (by positivity)
    have hA_le : (eE + 1) / 8 + (eE - 1) / (4 * Real.sqrt 3) ≤ A_c := by
      have heE_ge1 : 1 ≤ eE := Real.one_le_exp hE_nn
      have h1 : (eE - 1) / (4 * Real.sqrt 3) ≤ (eE - 1) * s3_hi := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hs3_le (by linarith)
      dsimp only [A_c]; have : 0 ≤ s3_hi := by dsimp only [s3_hi]; norm_num
      nlinarith
    have hB_le : eE / 3 ≤ B_c := by dsimp only [B_c]; linarith
    have hrew : ((eE + 1) / 8 + (eE - 1) / (4 * Real.sqrt 3)) * ((lamHi + lamLo) / 2) +
        (eE / 3) * ((lamHi - lamLo) / 2) ≤ A_c * ((lamHi + lamLo) / 2) + B_c * ((lamHi - lamLo) / 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hA_le (by linarith)) (mul_le_mul_of_nonneg_right hB_le (by linarith))
    have hrew2 : A_c * ((lamHi + lamLo) / 2) + B_c * ((lamHi - lamLo) / 2) = p_c * lamHi - q_c * lamLo := by
      dsimp only [p_c, q_c]; ring
    have hs_eq : β ^ 2 = s := rfl
    rw [hs_eq]; exact mul_le_mul_of_nonneg_left (hrew.trans (le_of_eq hrew2)) hs_pos.le
  refine hstep1.trans ?_
  have hp_nn : 0 ≤ p_c := by rw [hp_val]; norm_num
  have hq_nn : 0 ≤ q_c := by rw [hq_val]; norm_num
  set dl : ℝ := 5 / 6912
  by_cases hR1 : rR ≤ 1
  · -- Region 1: rR ∈ [0, 1], Shi = 3093/1000, dc = 2879/1000000
    set Shi : ℝ := 3093 / 1000
    set dc : ℝ := 2879 / 1000000
    have hdc_le : dc ≤ (Shi ^ 2 + 8 * Shi + 23) / (32 * (Shi + 3) ^ 2 * (1 + Shi) ^ 2) := by
      dsimp only [dc, Shi]; norm_num
    have hmax0 : max 0 (rR - 1) = 0 := max_eq_left (by linarith)
    have hlmax : su2LMax (β * max 0 (rR - 1)) = 1 / 4 := by
      rw [hmax0, mul_zero]; unfold su2LMax
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ Shi :=
      Real.sqrt_le_iff.mpr ⟨by dsimp only [Shi]; norm_num, by
        have h1 : (rR + 1) ^ 2 ≤ 4 := by nlinarith [hrR.1]
        have h2 : (β * (rR + 1)) ^ 2 = s * (rR + 1) ^ 2 := by dsimp only [s]; ring
        rw [h2]; dsimp only [Shi, s_max] at hs_le ⊢; nlinarith⟩
    have hcmin0 := su2CMin_ge_quartic (S_hi := Shi) (by dsimp only [Shi]; norm_num) hS_le
    have hcmin : 1 / 4 - (β * (rR + 1)) ^ 2 / 32 + dc * (β * (rR + 1)) ^ 4 ≤ su2CMin (β * (rR + 1)) :=
      le_trans (by linarith [mul_le_mul_of_nonneg_right hdc_le (show 0 ≤ (β * (rR + 1)) ^ 4 by positivity)]) hcmin0
    rw [hlmax]
    set y : ℝ := (rR + 1) ^ 2
    have hy_lo : 1 ≤ y := by dsimp only [y]; nlinarith [hrR.1]
    have hy_hi : y ≤ 4 := by dsimp only [y]; nlinarith [hrR.1]
    have hpow : (β * (rR + 1)) ^ 2 = s * y ∧ (β * (rR + 1)) ^ 4 = s ^ 2 * y ^ 2 := by
      dsimp only [s, y]; constructor <;> ring
    rw [hpow.1, hpow.2] at hcmin
    have h1 : s * (p_c * (1 / 4) - q_c * su2CMin (β * (rR + 1))) ≤
        s * ((p_c - q_c) / 4 + q_c * s * y / 32 - q_c * dc * s ^ 2 * y ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hcmin hq_nn]
    have hmono_s : s * ((p_c - q_c) / 4 + q_c * s * y / 32 - q_c * dc * s ^ 2 * y ^ 2) ≤
        s_max * ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) := by
      have hdiff : s_max * ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) -
          s * ((p_c - q_c) / 4 + q_c * s * y / 32 - q_c * dc * s ^ 2 * y ^ 2) =
          (s_max - s) * ((p_c - q_c) / 4 + (q_c * y / 32) * (s_max + s) - (q_c * dc * y ^ 2) * (s_max ^ 2 + s_max * s + s ^ 2)) := by ring
      have hfac : 0 ≤ (p_c - q_c) / 4 + (q_c * y / 32) * (s_max + s) - (q_c * dc * y ^ 2) * (s_max ^ 2 + s_max * s + s ^ 2) := by
        have hss : s_max ^ 2 + s_max * s + s ^ 2 ≤ 3 * s_max ^ 2 := by nlinarith
        have hterm1 : (1 / 20 : ℝ) ≤ (p_c - q_c) / 4 := by rw [hp_val, hq_val]; norm_num
        have hterm2 : 0 ≤ (q_c * y / 32) * (s_max + s) := by positivity
        have hqd_le : q_c * dc ≤ 1 / 1000 := by rw [hq_val]; dsimp only [dc]; norm_num
        have hy2_le : y ^ 2 ≤ 16 := by nlinarith
        have hsm2 : 3 * s_max ^ 2 ≤ 1 / 10 := by dsimp only [s_max]; norm_num
        have hterm3 : (q_c * dc * y ^ 2) * (s_max ^ 2 + s_max * s + s ^ 2) ≤ 1 / 20 := by
          have ha : q_c * dc * y ^ 2 ≤ 16 / 1000 := by nlinarith
          have hb : 0 ≤ q_c * dc * y ^ 2 := by positivity
          nlinarith
        linarith
      nlinarith
    have hmono_y : s_max * ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) ≤
        s_max * ((p_c - q_c) / 4 + q_c * s_max * 4 / 32 - q_c * dc * s_max ^ 2 * 16) := by
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [s_max]; positivity)
      have hdiff : ((p_c - q_c) / 4 + q_c * s_max * 4 / 32 - q_c * dc * s_max ^ 2 * 16) -
          ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) =
          (4 - y) * q_c * s_max * (1 / 32 - dc * s_max * (4 + y)) := by ring
      have hpos : 0 ≤ 1 / 32 - dc * s_max * (4 + y) := by
        have h1 : dc * s_max ≤ 1 / 1000 := by dsimp only [dc, s_max]; norm_num
        nlinarith
      have hpre : 0 ≤ (4 - y) * q_c * s_max := by dsimp only [s_max]; nlinarith
      nlinarith
    have hnum : s_max * ((p_c - q_c) / 4 + q_c * s_max * 4 / 32 - q_c * dc * s_max ^ 2 * 16) ≤ C_slot := by
      rw [hp_val, hq_val]; dsimp only [C_slot, dc, s_max]; norm_num
    linarith
  · push Not at hR1
    have hmax : max 0 (rR - 1) = rR - 1 := max_eq_right (by linarith)
    rw [hmax]
    have hlmax := su2LMax_le_quartic (β * (rR - 1))
    have hpow_m : (β * (rR - 1)) ^ 2 = s * (rR - 1) ^ 2 ∧ (β * (rR - 1)) ^ 4 = s ^ 2 * (rR - 1) ^ 4 := by
      dsimp only [s]; constructor <;> ring
    have hpow_p : (β * (rR + 1)) ^ 2 = s * (rR + 1) ^ 2 ∧ (β * (rR + 1)) ^ 4 = s ^ 2 * (rR + 1) ^ 4 := by
      dsimp only [s]; constructor <;> ring
    rw [hpow_m.1, hpow_m.2] at hlmax
    by_cases hR2 : rR ≤ 5 / 2
    · -- Region 2: rR ∈ (1, 5/2], Shi = 131/40, dc = 2602/1000000
      set Shi : ℝ := 131 / 40
      set dc : ℝ := 2602 / 1000000
      have hdc_le : dc ≤ (Shi ^ 2 + 8 * Shi + 23) / (32 * (Shi + 3) ^ 2 * (1 + Shi) ^ 2) := by
        dsimp only [dc, Shi]; norm_num
      have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ Shi :=
        Real.sqrt_le_iff.mpr ⟨by dsimp only [Shi]; norm_num, by
          rw [hpow_p.1]; have : (rR + 1) ^ 2 ≤ (7 / 2) ^ 2 := by nlinarith
          dsimp only [Shi, s_max] at hs_le ⊢; nlinarith⟩
      have hcmin0 := su2CMin_ge_quartic (S_hi := Shi) (by dsimp only [Shi]; norm_num) hS_le
      have hcmin : 1 / 4 - (β * (rR + 1)) ^ 2 / 32 + dc * (β * (rR + 1)) ^ 4 ≤ su2CMin (β * (rR + 1)) :=
        le_trans (by linarith [mul_le_mul_of_nonneg_right hdc_le (show 0 ≤ (β * (rR + 1)) ^ 4 by positivity)]) hcmin0
      rw [hpow_p.1, hpow_p.2] at hcmin
      set c0 : ℝ := (p_c - q_c) / 4
      set c1 : ℝ := q_c * (rR + 1) ^ 2 / 32 - p_c * (rR - 1) ^ 2 / 96
      set c2 : ℝ := p_c * dl * (rR - 1) ^ 4 - q_c * dc * (rR + 1) ^ 4
      have h1 : s * (p_c * su2LMax (β * (rR - 1)) - q_c * su2CMin (β * (rR + 1))) ≤
          s * (c0 + c1 * s + c2 * s ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
        have ha := mul_le_mul_of_nonneg_left hlmax hp_nn
        have hb := mul_le_mul_of_nonneg_left hcmin hq_nn
        dsimp only [c0, c1, c2, dl]; linarith
      have hmono_s : s * (c0 + c1 * s + c2 * s ^ 2) ≤ s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) := by
        have hdiff : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) - s * (c0 + c1 * s + c2 * s ^ 2) =
            (s_max - s) * (c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2)) := by ring
        have hc1_lo : -(1 / 100 : ℝ) ≤ c1 := by
          have hm : (rR - 1) ^ 2 ≤ 9 / 4 := by nlinarith
          have hp : 4 ≤ (rR + 1) ^ 2 := by nlinarith
          have hq_lo : 4 / 100 ≤ q_c := by rw [hq_val]; norm_num
          have hp_hi : p_c ≤ 31 / 100 := by rw [hp_val]; norm_num
          dsimp only [c1]; nlinarith
        have hc2_lo : -(1 / 50 : ℝ) ≤ c2 := by
          have hp4 : (rR + 1) ^ 4 ≤ (7 / 2) ^ 4 := by
            have h1 : (rR + 1) ^ 2 ≤ (7 / 2) ^ 2 := by nlinarith
            nlinarith
          have hm4 : 0 ≤ (rR - 1) ^ 4 := by positivity
          have hqd : q_c * dc ≤ 12 / 100000 := by rw [hq_val]; dsimp only [dc]; norm_num
          have hpd : 0 ≤ p_c * dl := by positivity
          dsimp only [c2]; nlinarith
        have hc0_lo : (6 / 100 : ℝ) ≤ c0 := by dsimp only [c0]; rw [hp_val, hq_val]; norm_num
        have hfac : 0 ≤ c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by
          have h1 : -(1 / 100 : ℝ) * (2 * s_max) ≤ c1 * (s_max + s) := by nlinarith
          have h2 : -(1 / 50 : ℝ) * (3 * s_max ^ 2) ≤ c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by nlinarith
          have hsm : s_max = 9 / 64 := by dsimp only [s_max]; norm_num
          rw [hsm] at h1 h2; linarith
        nlinarith
      have hpoly : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) ≤ C_slot := by
        set u : ℝ := rR - 2
        have hu_lo : -1 ≤ u := by dsimp only [u]; linarith
        have hu_hi : u ≤ 1 / 2 := by dsimp only [u]; linarith
        have hrm : rR - 1 = u + 1 := by dsimp only [u]; ring
        have hrp : rR + 1 = u + 3 := by dsimp only [u]; ring
        have hexp : C_slot - s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) =
            (C_slot - s_max * (c0 + s_max * (9 * q_c / 32 - p_c / 96) + s_max ^ 2 * (p_c * dl - 81 * q_c * dc))) +
            (-s_max ^ 2 * (6 * q_c / 32 - 2 * p_c / 96) - s_max ^ 3 * (4 * p_c * dl - 108 * q_c * dc)) * u +
            (-s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (6 * p_c * dl - 54 * q_c * dc)) * u ^ 2 +
            (-s_max ^ 3 * (4 * p_c * dl - 12 * q_c * dc)) * u ^ 3 +
            (-s_max ^ 3 * (p_c * dl - q_c * dc)) * u ^ 4 := by
          dsimp only [c0, c1, c2]; rw [hrm, hrp]; ring
        set b0 := C_slot - s_max * (c0 + s_max * (9 * q_c / 32 - p_c / 96) + s_max ^ 2 * (p_c * dl - 81 * q_c * dc))
        set b1 := -s_max ^ 2 * (6 * q_c / 32 - 2 * p_c / 96) - s_max ^ 3 * (4 * p_c * dl - 108 * q_c * dc)
        set b2 := -s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (6 * p_c * dl - 54 * q_c * dc)
        set b3 := -s_max ^ 3 * (4 * p_c * dl - 12 * q_c * dc)
        set b4 := -s_max ^ 3 * (p_c * dl - q_c * dc)
        have hb0 : 15 / 1000000 ≤ b0 := by dsimp only [b0, C_slot, c0, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb1 : -(1 / 100000 : ℝ) ≤ b1 ∧ b1 ≤ 1 / 100000 := by dsimp only [b1, dl, dc, s_max]; rw [hp_val, hq_val]; constructor <;> norm_num
        have hb2 : 4 / 100000 ≤ b2 := by dsimp only [b2, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb3 : -(2 / 1000000 : ℝ) ≤ b3 ∧ b3 ≤ 2 / 1000000 := by dsimp only [b3, dl, dc, s_max]; rw [hp_val, hq_val]; constructor <;> norm_num
        have hb4 : -(2 / 1000000 : ℝ) ≤ b4 := by dsimp only [b4, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have htail : -(4 / 1000000 : ℝ) * u ^ 2 ≤ b3 * u ^ 3 + b4 * u ^ 4 := by
          have h1 : -(2 / 1000000 : ℝ) * u ^ 2 ≤ b3 * u ^ 3 := by
            have hu3 : |u ^ 3| ≤ u ^ 2 := by
              rw [show u ^ 3 = u ^ 2 * u by ring, abs_mul, abs_of_nonneg (sq_nonneg u)]
              have habs : |u| ≤ 1 := abs_le.mpr ⟨hu_lo, by linarith⟩
              nlinarith [sq_nonneg u]
            have hb3a : |b3| ≤ 2 / 1000000 := abs_le.mpr hb3
            have hmul : |b3 * u ^ 3| ≤ (2 / 1000000 : ℝ) * u ^ 2 := by
              rw [abs_mul]; exact (mul_le_mul hb3a hu3 (abs_nonneg _) (by norm_num))
            linarith [(abs_le.mp hmul).1]
          have h2 : -(2 / 1000000 : ℝ) * u ^ 2 ≤ b4 * u ^ 4 := by
            have : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
            nlinarith [sq_nonneg u]
          linarith
        have hquad : 0 ≤ b0 + b1 * u + (b2 - 4 / 1000000) * u ^ 2 := by
          have hdisc : b1 ^ 2 ≤ 4 * b0 * (b2 - 4 / 1000000) := by nlinarith [hb0, hb1.1, hb1.2, hb2]
          nlinarith [sq_nonneg (2 * (b2 - 4 / 1000000) * u + b1)]
        linarith
      linarith
    · -- Region 3: rR ∈ (5/2, 5], Shi = 15/4, dc = 2038/1000000
      push Not at hR2
      set Shi : ℝ := 15 / 4
      set dc : ℝ := 2038 / 1000000
      have hdc_le : dc ≤ (Shi ^ 2 + 8 * Shi + 23) / (32 * (Shi + 3) ^ 2 * (1 + Shi) ^ 2) := by
        dsimp only [dc, Shi]; norm_num
      have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ Shi :=
        Real.sqrt_le_iff.mpr ⟨by dsimp only [Shi]; norm_num, by
          rw [hpow_p.1]; have : (rR + 1) ^ 2 ≤ 36 := by nlinarith [hrR.2]
          dsimp only [Shi, s_max] at hs_le ⊢; nlinarith⟩
      have hcmin0 := su2CMin_ge_quartic (S_hi := Shi) (by dsimp only [Shi]; norm_num) hS_le
      have hcmin : 1 / 4 - (β * (rR + 1)) ^ 2 / 32 + dc * (β * (rR + 1)) ^ 4 ≤ su2CMin (β * (rR + 1)) :=
        le_trans (by linarith [mul_le_mul_of_nonneg_right hdc_le (show 0 ≤ (β * (rR + 1)) ^ 4 by positivity)]) hcmin0
      rw [hpow_p.1, hpow_p.2] at hcmin
      set c0 : ℝ := (p_c - q_c) / 4
      set c1 : ℝ := q_c * (rR + 1) ^ 2 / 32 - p_c * (rR - 1) ^ 2 / 96
      set c2 : ℝ := p_c * dl * (rR - 1) ^ 4 - q_c * dc * (rR + 1) ^ 4
      have h1 : s * (p_c * su2LMax (β * (rR - 1)) - q_c * su2CMin (β * (rR + 1))) ≤
          s * (c0 + c1 * s + c2 * s ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
        have ha := mul_le_mul_of_nonneg_left hlmax hp_nn
        have hb := mul_le_mul_of_nonneg_left hcmin hq_nn
        dsimp only [c0, c1, c2, dl]; linarith
      have hmono_s : s * (c0 + c1 * s + c2 * s ^ 2) ≤ s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) := by
        have hdiff : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) - s * (c0 + c1 * s + c2 * s ^ 2) =
            (s_max - s) * (c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2)) := by ring
        have hc1_lo : -(1 / 20 : ℝ) ≤ c1 := by
          have hm : (rR - 1) ^ 2 ≤ 16 := by nlinarith [hrR.2]
          have hp : 4 ≤ (rR + 1) ^ 2 := by nlinarith
          have hq_lo : 4 / 100 ≤ q_c := by rw [hq_val]; norm_num
          have hp_hi : p_c ≤ 31 / 100 := by rw [hp_val]; norm_num
          dsimp only [c1]; nlinarith
        have hc2_lo : -(1 / 8 : ℝ) ≤ c2 := by
          have hp4 : (rR + 1) ^ 4 ≤ 1296 := by
            have h1 : (rR + 1) ^ 2 ≤ 36 := by nlinarith [hrR.2]
            nlinarith
          have hm4 : 0 ≤ (rR - 1) ^ 4 := by positivity
          have hqd : q_c * dc ≤ 9 / 100000 := by rw [hq_val]; dsimp only [dc]; norm_num
          have hpd : 0 ≤ p_c * dl := by positivity
          dsimp only [c2]; nlinarith
        have hc0_lo : (6 / 100 : ℝ) ≤ c0 := by dsimp only [c0]; rw [hp_val, hq_val]; norm_num
        have hfac : 0 ≤ c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by
          have h1 : -(1 / 20 : ℝ) * (2 * s_max) ≤ c1 * (s_max + s) := by nlinarith
          have h2 : -(1 / 8 : ℝ) * (3 * s_max ^ 2) ≤ c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by nlinarith
          have hsm : s_max = 9 / 64 := by dsimp only [s_max]; norm_num
          rw [hsm] at h1 h2; linarith
        nlinarith
      have hpoly : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) ≤ C_slot := by
        set u : ℝ := rR - 5 / 2
        have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
        have hu_hi : u ≤ 5 / 2 := by dsimp only [u]; linarith [hrR.2]
        have hrm : rR - 1 = u + 3 / 2 := by dsimp only [u]; ring
        have hrp : rR + 1 = u + 7 / 2 := by dsimp only [u]; ring
        have hexp : C_slot - s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) =
            (C_slot - s_max * (c0 + s_max * (49 / 4 * q_c / 32 - 9 / 4 * p_c / 96) +
              s_max ^ 2 * (81 / 16 * p_c * dl - 2401 / 16 * q_c * dc))) +
            (-s_max ^ 2 * (7 * q_c / 32 - 3 * p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 343 / 2 * q_c * dc)) * u +
            (-s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 147 / 2 * q_c * dc)) * u ^ 2 +
            (-s_max ^ 3 * (6 * p_c * dl - 14 * q_c * dc)) * u ^ 3 +
            (-s_max ^ 3 * (p_c * dl - q_c * dc)) * u ^ 4 := by
          dsimp only [c0, c1, c2]; rw [hrm, hrp]; ring
        set b0 := C_slot - s_max * (c0 + s_max * (49 / 4 * q_c / 32 - 9 / 4 * p_c / 96) +
          s_max ^ 2 * (81 / 16 * p_c * dl - 2401 / 16 * q_c * dc))
        set b1 := -s_max ^ 2 * (7 * q_c / 32 - 3 * p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 343 / 2 * q_c * dc)
        set b2 := -s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 147 / 2 * q_c * dc)
        set b3 := -s_max ^ 3 * (6 * p_c * dl - 14 * q_c * dc)
        set b4 := -s_max ^ 3 * (p_c * dl - q_c * dc)
        have hb0 : 0 ≤ b0 := by dsimp only [b0, C_slot, c0, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb1 : 0 ≤ b1 := by dsimp only [b1, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb2 : 4 / 100000 ≤ b2 := by dsimp only [b2, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb3 : -(1 / 1000000 : ℝ) ≤ b3 := by dsimp only [b3, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb4 : -(1 / 1000000 : ℝ) ≤ b4 := by dsimp only [b4, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have htail : -(10 / 1000000 : ℝ) * u ^ 2 ≤ b3 * u ^ 3 + b4 * u ^ 4 := by
          have hu3 : u ^ 3 ≤ (5 / 2 : ℝ) * u ^ 2 := by nlinarith [sq_nonneg u]
          have hu4 : u ^ 4 ≤ (25 / 4 : ℝ) * u ^ 2 := by nlinarith [sq_nonneg u]
          nlinarith [sq_nonneg u]
        nlinarith [sq_nonneg u, mul_nonneg hb1 hu_nn]
      linarith

/-- Explicit Bhatia–Davis slot coefficient for `OpenBox4` up to `β ≤ 41 / 100`. -/
def cSlotOpenBox41 : ℝ := 1 / 90 - 1 / 1000000

/-- **Exact Closed-Form Slot Bound at `β ≤ 41 / 100` (`slotCoeffBD β rR ≤ 1/90 - 1/1000000`)!**
Pure `nlinarith` / `norm_num`, ZERO `native_decide`! -/
theorem bhatia_davis_cert_openbox_41_100_explicit {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 41 / 100) :
    ∀ rR ∈ Icc (0 : ℝ) 5, slotCoeffBD β rR ≤ cSlotOpenBox41 := by
  intro rR hrR
  change slotCoeffBD β rR ≤ 1 / 90 - 1 / 1000000
  set C_slot : ℝ := 1 / 90 - 1 / 1000000
  set s : ℝ := β ^ 2
  set s_max : ℝ := (41 / 100 : ℝ) ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos hβ_pos
  have hs_le : s ≤ s_max := by dsimp only [s, s_max]; nlinarith
  set S5 : ℝ := Real.sqrt (9 + 16 * β ^ 2)
  set E : ℝ := 150 * β ^ 4 / ((S5 + 3) * (1 + S5) ^ 2)
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hE_hi : E ≤ 150 * s_max ^ 2 / ((3419 / 1000 + 3) * (1 + 3419 / 1000) ^ 2) := by
    have hS5_lo : (3419 / 1000 : ℝ) ≤ Real.sqrt (9 + 16 * s_max) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by dsimp only [s_max]; norm_num)
    let Sf : ℝ → ℝ := fun t => Real.sqrt (9 + 16 * t)
    let Ef : ℝ → ℝ := fun t => 150 * t ^ 2 / ((Sf t + 3) * (1 + Sf t) ^ 2)
    have hEf_mono : Ef s ≤ Ef s_max := by
      have hderiv : ∀ t ∈ Icc (0 : ℝ) s_max, HasDerivAt Ef
          (150 * t * (2 * Sf t * (Sf t + 3) * (1 + Sf t) - 8 * t * (3 * Sf t + 7)) /
            (Sf t * (Sf t + 3) ^ 2 * (1 + Sf t) ^ 3)) t := by
        intro t ht
        have hpos_in : 0 < 9 + 16 * t := by linarith [ht.1]
        have hSt_pos : 0 < Sf t := Real.sqrt_pos.mpr hpos_in
        have hS_d : HasDerivAt Sf (8 / Sf t) t := by
          have hi : HasDerivAt (fun x : ℝ => 9 + 16 * x) 16 t := by
            simpa using ((hasDerivAt_id t).const_mul 16).const_add 9
          convert (Real.hasDerivAt_sqrt hpos_in.ne').comp t hi using 1
          field_simp [hSt_pos.ne']
        have hden_d : HasDerivAt (fun x => (Sf x + 3) * (1 + Sf x) ^ 2)
            ((3 * Sf t + 7) * (1 + Sf t) * (8 / Sf t)) t := by
          convert (hS_d.add_const 3).mul ((hS_d.const_add 1).pow 2) using 1; norm_num; ring
        have hnum_d : HasDerivAt (fun x : ℝ => 150 * x ^ 2) (300 * t) t := by
          have h1 := ((hasDerivAt_id t).pow 2).const_mul (150 : ℝ)
          convert h1 using 1; norm_num; ring
        have hden_pos : 0 < (Sf t + 3) * (1 + Sf t) ^ 2 := by positivity
        convert hnum_d.div hden_d hden_pos.ne' using 1
        have h1S : 0 < 1 + Sf t := by linarith
        have hS3 : 0 < Sf t + 3 := by linarith
        field_simp [hSt_pos.ne', h1S.ne', hS3.ne']
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s_max)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          rw [interior_Icc] at ht
          have hS3 : 3 ≤ Sf t := (Real.le_sqrt (by norm_num) (by linarith [ht.1])).mpr (by linarith [ht.1])
          have ht_le : t ≤ 1 / 4 := ht.2.le.trans (by dsimp only [s_max]; norm_num)
          have hnum : 0 ≤ 2 * Sf t * (Sf t + 3) * (1 + Sf t) - 8 * t * (3 * Sf t + 7) := by
            have h1 : 8 * t * (3 * Sf t + 7) ≤ 2 * (3 * Sf t + 7) := by nlinarith
            have h2 : 2 * Sf t * (Sf t + 3) * (1 + Sf t) - 2 * (3 * Sf t + 7) =
                (Sf t - 3) * (2 * Sf t ^ 2 + 14 * Sf t + 42) + 112 := by ring
            nlinarith
          have hden : 0 < Sf t * (Sf t + 3) ^ 2 * (1 + Sf t) ^ 3 := by positivity
          exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1.le) hnum) hden.le)
      exact hm ⟨hs_pos.le, hs_le⟩ ⟨by dsimp only [s_max]; norm_num, le_rfl⟩ hs_le
    have hEq : E = Ef s := by dsimp only [E, Ef, Sf, S5, s]; ring
    rw [hEq]
    refine hEf_mono.trans ?_
    dsimp only [Ef, Sf]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity))
  set eE_hi : ℝ := 10345 / 10000
  have heE_le : Real.exp E ≤ eE_hi := by
    have hE_up : E ≤ 339 / 10000 := hE_hi.trans (by dsimp only [s_max]; norm_num)
    have h1 : Real.exp E ≤ Real.exp (339 / 10000) := Real.exp_le_exp.mpr hE_up
    have h2 := exp_le_inv_cubic (x := 339 / 10000) (by norm_num) (by norm_num)
    have h3 : 1 / (1 - (339 / 10000 : ℝ) + (339 / 10000) ^ 2 / 2 - (339 / 10000) ^ 3 / 6) ≤ eE_hi := by
      dsimp only [eE_hi]; norm_num
    linarith
  set s3_hi : ℝ := 14434 / 100000
  have hs3_le : 1 / (4 * Real.sqrt 3) ≤ s3_hi := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (1 : ℝ) ^ 2 ≤ (s3_hi * (4 * Real.sqrt 3)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; dsimp only [s3_hi]; norm_num
    nlinarith [show 0 ≤ s3_hi * (4 * Real.sqrt 3) by dsimp only [s3_hi]; positivity]
  set A_c : ℝ := (eE_hi + 1) / 8 + (eE_hi - 1) * s3_hi
  set B_c : ℝ := eE_hi / 3
  set p_c : ℝ := (A_c + B_c) / 2
  set q_c : ℝ := (B_c - A_c) / 2
  have hp_val : p_c = 181237669 / 600000000 := by dsimp only [p_c, A_c, B_c, eE_hi, s3_hi]; norm_num
  have hq_val : q_c = 25662331 / 600000000 := by dsimp only [q_c, A_c, B_c, eE_hi, s3_hi]; norm_num
  have hstep1 : slotCoeffBD β rR ≤ s * (p_c * su2LMax (β * max 0 (rR - 1)) - q_c * su2CMin (β * (rR + 1))) := by
    unfold slotCoeffBD
    set eE := Real.exp E
    set lamHi := su2LMax (β * max 0 (rR - 1))
    set lamLo := su2CMin (β * (rR + 1))
    have hβrR_le3 : β * (rR + 1) ≤ 3 := by nlinarith [hrR.1, hrR.2]
    have hβrR_nn : 0 ≤ β * (rR + 1) := by have := hrR.1; positivity
    have hlamHi_ge : lamLo ≤ lamHi := by
      have hS1 : 3 ≤ Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
      have hS2 : Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2) ≤ Real.sqrt (9 + (β * (rR + 1)) ^ 2) :=
        Real.sqrt_le_sqrt (by
          have h1 : max 0 (rR - 1) ≤ rR + 1 := max_le (by linarith [hrR.1]) (by linarith)
          have h2 : 0 ≤ max 0 (rR - 1) := le_max_left _ _
          have h3 : β * max 0 (rR - 1) ≤ β * (rR + 1) := mul_le_mul_of_nonneg_left h1 hβ_pos.le
          have h4 : 0 ≤ β * max 0 (rR - 1) := mul_nonneg hβ_pos.le h2
          nlinarith)
      dsimp only [lamLo, lamHi, su2CMin, su2LMax]
      set S1 := Real.sqrt (9 + (β * max 0 (rR - 1)) ^ 2)
      set S2 := Real.sqrt (9 + (β * (rR + 1)) ^ 2)
      have hS2_le7 : S2 ≤ 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (7 - S2) * (1 + S1) ≤ (7 - S2) * (1 + S2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [sq_nonneg (S2 - 3)]
    have hlamLo_nn : 0 ≤ lamLo := by
      dsimp only [lamLo, su2CMin]
      have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ 7 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      exact div_nonneg (by linarith) (by positivity)
    have hA_le : (eE + 1) / 8 + (eE - 1) / (4 * Real.sqrt 3) ≤ A_c := by
      have heE_ge1 : 1 ≤ eE := Real.one_le_exp hE_nn
      have h1 : (eE - 1) / (4 * Real.sqrt 3) ≤ (eE - 1) * s3_hi := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hs3_le (by linarith)
      dsimp only [A_c]; have : 0 ≤ s3_hi := by dsimp only [s3_hi]; norm_num
      nlinarith
    have hB_le : eE / 3 ≤ B_c := by dsimp only [B_c]; linarith
    have hrew : ((eE + 1) / 8 + (eE - 1) / (4 * Real.sqrt 3)) * ((lamHi + lamLo) / 2) +
        (eE / 3) * ((lamHi - lamLo) / 2) ≤ A_c * ((lamHi + lamLo) / 2) + B_c * ((lamHi - lamLo) / 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hA_le (by linarith)) (mul_le_mul_of_nonneg_right hB_le (by linarith))
    have hrew2 : A_c * ((lamHi + lamLo) / 2) + B_c * ((lamHi - lamLo) / 2) = p_c * lamHi - q_c * lamLo := by
      dsimp only [p_c, q_c]; ring
    have hs_eq : β ^ 2 = s := rfl
    rw [hs_eq]; exact mul_le_mul_of_nonneg_left (hrew.trans (le_of_eq hrew2)) hs_pos.le
  refine hstep1.trans ?_
  have hp_nn : 0 ≤ p_c := by rw [hp_val]; norm_num
  have hq_nn : 0 ≤ q_c := by rw [hq_val]; norm_num
  set dl : ℝ := 5 / 6912
  by_cases hR1 : rR ≤ 1
  · -- Region 1: rR ∈ [0, 1], Shi = 3111/1000, dc = 2850/1000000
    set Shi : ℝ := 3111 / 1000
    set dc : ℝ := 2850 / 1000000
    have hdc_le : dc ≤ (Shi ^ 2 + 8 * Shi + 23) / (32 * (Shi + 3) ^ 2 * (1 + Shi) ^ 2) := by
      dsimp only [dc, Shi]; norm_num
    have hmax0 : max 0 (rR - 1) = 0 := max_eq_left (by linarith)
    have hlmax : su2LMax (β * max 0 (rR - 1)) = 1 / 4 := by
      rw [hmax0, mul_zero]; unfold su2LMax
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ Shi :=
      Real.sqrt_le_iff.mpr ⟨by dsimp only [Shi]; norm_num, by
        have h1 : (rR + 1) ^ 2 ≤ 4 := by nlinarith [hrR.1]
        have h2 : (β * (rR + 1)) ^ 2 = s * (rR + 1) ^ 2 := by dsimp only [s]; ring
        rw [h2]; dsimp only [Shi, s_max] at hs_le ⊢; nlinarith⟩
    have hcmin0 := su2CMin_ge_quartic (S_hi := Shi) (by dsimp only [Shi]; norm_num) hS_le
    have hcmin : 1 / 4 - (β * (rR + 1)) ^ 2 / 32 + dc * (β * (rR + 1)) ^ 4 ≤ su2CMin (β * (rR + 1)) :=
      le_trans (by linarith [mul_le_mul_of_nonneg_right hdc_le (show 0 ≤ (β * (rR + 1)) ^ 4 by positivity)]) hcmin0
    rw [hlmax]
    set y : ℝ := (rR + 1) ^ 2
    have hy_lo : 1 ≤ y := by dsimp only [y]; nlinarith [hrR.1]
    have hy_hi : y ≤ 4 := by dsimp only [y]; nlinarith [hrR.1]
    have hpow : (β * (rR + 1)) ^ 2 = s * y ∧ (β * (rR + 1)) ^ 4 = s ^ 2 * y ^ 2 := by
      dsimp only [s, y]; constructor <;> ring
    rw [hpow.1, hpow.2] at hcmin
    have h1 : s * (p_c * (1 / 4) - q_c * su2CMin (β * (rR + 1))) ≤
        s * ((p_c - q_c) / 4 + q_c * s * y / 32 - q_c * dc * s ^ 2 * y ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hcmin hq_nn]
    have hmono_s : s * ((p_c - q_c) / 4 + q_c * s * y / 32 - q_c * dc * s ^ 2 * y ^ 2) ≤
        s_max * ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) := by
      have hdiff : s_max * ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) -
          s * ((p_c - q_c) / 4 + q_c * s * y / 32 - q_c * dc * s ^ 2 * y ^ 2) =
          (s_max - s) * ((p_c - q_c) / 4 + (q_c * y / 32) * (s_max + s) - (q_c * dc * y ^ 2) * (s_max ^ 2 + s_max * s + s ^ 2)) := by ring
      have hfac : 0 ≤ (p_c - q_c) / 4 + (q_c * y / 32) * (s_max + s) - (q_c * dc * y ^ 2) * (s_max ^ 2 + s_max * s + s ^ 2) := by
        have hss : s_max ^ 2 + s_max * s + s ^ 2 ≤ 3 * s_max ^ 2 := by nlinarith
        have hterm1 : (1 / 20 : ℝ) ≤ (p_c - q_c) / 4 := by rw [hp_val, hq_val]; norm_num
        have hterm2 : 0 ≤ (q_c * y / 32) * (s_max + s) := by positivity
        have hqd_le : q_c * dc ≤ 1 / 1000 := by rw [hq_val]; dsimp only [dc]; norm_num
        have hy2_le : y ^ 2 ≤ 16 := by nlinarith
        have hsm2 : 3 * s_max ^ 2 ≤ 1 / 10 := by dsimp only [s_max]; norm_num
        have hterm3 : (q_c * dc * y ^ 2) * (s_max ^ 2 + s_max * s + s ^ 2) ≤ 1 / 20 := by
          have ha : q_c * dc * y ^ 2 ≤ 16 / 1000 := by nlinarith
          have hb : 0 ≤ q_c * dc * y ^ 2 := by positivity
          nlinarith
        linarith
      nlinarith
    have hmono_y : s_max * ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) ≤
        s_max * ((p_c - q_c) / 4 + q_c * s_max * 4 / 32 - q_c * dc * s_max ^ 2 * 16) := by
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [s_max]; positivity)
      have hdiff : ((p_c - q_c) / 4 + q_c * s_max * 4 / 32 - q_c * dc * s_max ^ 2 * 16) -
          ((p_c - q_c) / 4 + q_c * s_max * y / 32 - q_c * dc * s_max ^ 2 * y ^ 2) =
          (4 - y) * q_c * s_max * (1 / 32 - dc * s_max * (4 + y)) := by ring
      have hpos : 0 ≤ 1 / 32 - dc * s_max * (4 + y) := by
        have h1 : dc * s_max ≤ 1 / 1000 := by dsimp only [dc, s_max]; norm_num
        nlinarith
      have hpre : 0 ≤ (4 - y) * q_c * s_max := by dsimp only [s_max]; nlinarith
      nlinarith
    have hnum : s_max * ((p_c - q_c) / 4 + q_c * s_max * 4 / 32 - q_c * dc * s_max ^ 2 * 16) ≤ C_slot := by
      rw [hp_val, hq_val]; dsimp only [C_slot, dc, s_max]; norm_num
    linarith
  · push Not at hR1
    have hmax : max 0 (rR - 1) = rR - 1 := max_eq_right (by linarith)
    rw [hmax]
    have hlmax := su2LMax_le_quartic (β * (rR - 1))
    have hpow_m : (β * (rR - 1)) ^ 2 = s * (rR - 1) ^ 2 ∧ (β * (rR - 1)) ^ 4 = s ^ 2 * (rR - 1) ^ 4 := by
      dsimp only [s]; constructor <;> ring
    have hpow_p : (β * (rR + 1)) ^ 2 = s * (rR + 1) ^ 2 ∧ (β * (rR + 1)) ^ 4 = s ^ 2 * (rR + 1) ^ 4 := by
      dsimp only [s]; constructor <;> ring
    rw [hpow_m.1, hpow_m.2] at hlmax
    by_cases hR2 : rR ≤ 5 / 2
    · -- Region 2: rR ∈ (1, 5/2], Shi = 1663/500, dc = 2531/1000000
      set Shi : ℝ := 1663 / 500
      set dc : ℝ := 2531 / 1000000
      have hdc_le : dc ≤ (Shi ^ 2 + 8 * Shi + 23) / (32 * (Shi + 3) ^ 2 * (1 + Shi) ^ 2) := by
        dsimp only [dc, Shi]; norm_num
      have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ Shi :=
        Real.sqrt_le_iff.mpr ⟨by dsimp only [Shi]; norm_num, by
          rw [hpow_p.1]; have : (rR + 1) ^ 2 ≤ (7 / 2) ^ 2 := by nlinarith
          dsimp only [Shi, s_max] at hs_le ⊢; nlinarith⟩
      have hcmin0 := su2CMin_ge_quartic (S_hi := Shi) (by dsimp only [Shi]; norm_num) hS_le
      have hcmin : 1 / 4 - (β * (rR + 1)) ^ 2 / 32 + dc * (β * (rR + 1)) ^ 4 ≤ su2CMin (β * (rR + 1)) :=
        le_trans (by linarith [mul_le_mul_of_nonneg_right hdc_le (show 0 ≤ (β * (rR + 1)) ^ 4 by positivity)]) hcmin0
      rw [hpow_p.1, hpow_p.2] at hcmin
      set c0 : ℝ := (p_c - q_c) / 4
      set c1 : ℝ := q_c * (rR + 1) ^ 2 / 32 - p_c * (rR - 1) ^ 2 / 96
      set c2 : ℝ := p_c * dl * (rR - 1) ^ 4 - q_c * dc * (rR + 1) ^ 4
      have h1 : s * (p_c * su2LMax (β * (rR - 1)) - q_c * su2CMin (β * (rR + 1))) ≤
          s * (c0 + c1 * s + c2 * s ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
        have ha := mul_le_mul_of_nonneg_left hlmax hp_nn
        have hb := mul_le_mul_of_nonneg_left hcmin hq_nn
        dsimp only [c0, c1, c2, dl]; linarith
      have hmono_s : s * (c0 + c1 * s + c2 * s ^ 2) ≤ s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) := by
        have hdiff : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) - s * (c0 + c1 * s + c2 * s ^ 2) =
            (s_max - s) * (c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2)) := by ring
        have hc1_lo : -(1 / 100 : ℝ) ≤ c1 := by
          have hm : (rR - 1) ^ 2 ≤ 9 / 4 := by nlinarith
          have hp : 4 ≤ (rR + 1) ^ 2 := by nlinarith
          have hq_lo : 4 / 100 ≤ q_c := by rw [hq_val]; norm_num
          have hp_hi : p_c ≤ 31 / 100 := by rw [hp_val]; norm_num
          dsimp only [c1]; nlinarith
        have hc2_lo : -(1 / 50 : ℝ) ≤ c2 := by
          have hp4 : (rR + 1) ^ 4 ≤ (7 / 2) ^ 4 := by
            have h1 : (rR + 1) ^ 2 ≤ (7 / 2) ^ 2 := by nlinarith
            nlinarith
          have hm4 : 0 ≤ (rR - 1) ^ 4 := by positivity
          have hqd : q_c * dc ≤ 12 / 100000 := by rw [hq_val]; dsimp only [dc]; norm_num
          have hpd : 0 ≤ p_c * dl := by positivity
          dsimp only [c2]; nlinarith
        have hc0_lo : (6 / 100 : ℝ) ≤ c0 := by dsimp only [c0]; rw [hp_val, hq_val]; norm_num
        have hfac : 0 ≤ c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by
          have h1 : -(1 / 100 : ℝ) * (2 * s_max) ≤ c1 * (s_max + s) := by nlinarith
          have h2 : -(1 / 50 : ℝ) * (3 * s_max ^ 2) ≤ c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by nlinarith
          have hsm : s_max = 1681 / 10000 := by dsimp only [s_max]; norm_num
          rw [hsm] at h1 h2; linarith
        nlinarith
      have hpoly : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) ≤ C_slot := by
        set u : ℝ := rR - 2
        have hu_lo : -1 ≤ u := by dsimp only [u]; linarith
        have hu_hi : u ≤ 1 / 2 := by dsimp only [u]; linarith
        have hrm : rR - 1 = u + 1 := by dsimp only [u]; ring
        have hrp : rR + 1 = u + 3 := by dsimp only [u]; ring
        have hexp : C_slot - s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) =
            (C_slot - s_max * (c0 + s_max * (9 * q_c / 32 - p_c / 96) + s_max ^ 2 * (p_c * dl - 81 * q_c * dc))) +
            (-s_max ^ 2 * (6 * q_c / 32 - 2 * p_c / 96) - s_max ^ 3 * (4 * p_c * dl - 108 * q_c * dc)) * u +
            (-s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (6 * p_c * dl - 54 * q_c * dc)) * u ^ 2 +
            (-s_max ^ 3 * (4 * p_c * dl - 12 * q_c * dc)) * u ^ 3 +
            (-s_max ^ 3 * (p_c * dl - q_c * dc)) * u ^ 4 := by
          dsimp only [c0, c1, c2]; rw [hrm, hrp]; ring
        set b0 := C_slot - s_max * (c0 + s_max * (9 * q_c / 32 - p_c / 96) + s_max ^ 2 * (p_c * dl - 81 * q_c * dc))
        set b1 := -s_max ^ 2 * (6 * q_c / 32 - 2 * p_c / 96) - s_max ^ 3 * (4 * p_c * dl - 108 * q_c * dc)
        set b2 := -s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (6 * p_c * dl - 54 * q_c * dc)
        set b3 := -s_max ^ 3 * (4 * p_c * dl - 12 * q_c * dc)
        set b4 := -s_max ^ 3 * (p_c * dl - q_c * dc)
        have hb0 : 25 / 10000000 ≤ b0 := by dsimp only [b0, C_slot, c0, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb1 : -(4 / 1000000 : ℝ) ≤ b1 ∧ b1 ≤ 4 / 1000000 := by dsimp only [b1, dl, dc, s_max]; rw [hp_val, hq_val]; constructor <;> norm_num
        have hb2 : 7 / 100000 ≤ b2 := by dsimp only [b2, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb3 : -(3 / 1000000 : ℝ) ≤ b3 ∧ b3 ≤ 3 / 1000000 := by dsimp only [b3, dl, dc, s_max]; rw [hp_val, hq_val]; constructor <;> norm_num
        have hb4 : -(2 / 1000000 : ℝ) ≤ b4 := by dsimp only [b4, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have htail : -(5 / 1000000 : ℝ) * u ^ 2 ≤ b3 * u ^ 3 + b4 * u ^ 4 := by
          have h1 : -(3 / 1000000 : ℝ) * u ^ 2 ≤ b3 * u ^ 3 := by
            have hu3 : |u ^ 3| ≤ u ^ 2 := by
              rw [show u ^ 3 = u ^ 2 * u by ring, abs_mul, abs_of_nonneg (sq_nonneg u)]
              have habs : |u| ≤ 1 := abs_le.mpr ⟨hu_lo, by linarith⟩
              nlinarith [sq_nonneg u]
            have hb3a : |b3| ≤ 3 / 1000000 := abs_le.mpr hb3
            have hmul : |b3 * u ^ 3| ≤ (3 / 1000000 : ℝ) * u ^ 2 := by
              rw [abs_mul]; exact (mul_le_mul hb3a hu3 (abs_nonneg _) (by norm_num))
            linarith [(abs_le.mp hmul).1]
          have h2 : -(2 / 1000000 : ℝ) * u ^ 2 ≤ b4 * u ^ 4 := by
            have : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
            nlinarith [sq_nonneg u]
          linarith
        have hquad : 0 ≤ b0 + b1 * u + (b2 - 5 / 1000000) * u ^ 2 := by
          have hdisc : b1 ^ 2 ≤ 4 * b0 * (b2 - 5 / 1000000) := by nlinarith [hb0, hb1.1, hb1.2, hb2]
          nlinarith [sq_nonneg (2 * (b2 - 5 / 1000000) * u + b1)]
        linarith
      linarith
    · -- Region 3: rR ∈ (5/2, 5], Shi = 97/25, dc = 1915/1000000
      push Not at hR2
      set Shi : ℝ := 97 / 25
      set dc : ℝ := 1915 / 1000000
      have hdc_le : dc ≤ (Shi ^ 2 + 8 * Shi + 23) / (32 * (Shi + 3) ^ 2 * (1 + Shi) ^ 2) := by
        dsimp only [dc, Shi]; norm_num
      have hS_le : Real.sqrt (9 + (β * (rR + 1)) ^ 2) ≤ Shi :=
        Real.sqrt_le_iff.mpr ⟨by dsimp only [Shi]; norm_num, by
          rw [hpow_p.1]; have : (rR + 1) ^ 2 ≤ 36 := by nlinarith [hrR.2]
          dsimp only [Shi, s_max] at hs_le ⊢; nlinarith⟩
      have hcmin0 := su2CMin_ge_quartic (S_hi := Shi) (by dsimp only [Shi]; norm_num) hS_le
      have hcmin : 1 / 4 - (β * (rR + 1)) ^ 2 / 32 + dc * (β * (rR + 1)) ^ 4 ≤ su2CMin (β * (rR + 1)) :=
        le_trans (by linarith [mul_le_mul_of_nonneg_right hdc_le (show 0 ≤ (β * (rR + 1)) ^ 4 by positivity)]) hcmin0
      rw [hpow_p.1, hpow_p.2] at hcmin
      set c0 : ℝ := (p_c - q_c) / 4
      set c1 : ℝ := q_c * (rR + 1) ^ 2 / 32 - p_c * (rR - 1) ^ 2 / 96
      set c2 : ℝ := p_c * dl * (rR - 1) ^ 4 - q_c * dc * (rR + 1) ^ 4
      have h1 : s * (p_c * su2LMax (β * (rR - 1)) - q_c * su2CMin (β * (rR + 1))) ≤
          s * (c0 + c1 * s + c2 * s ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
        have ha := mul_le_mul_of_nonneg_left hlmax hp_nn
        have hb := mul_le_mul_of_nonneg_left hcmin hq_nn
        dsimp only [c0, c1, c2, dl]; linarith
      have hmono_s : s * (c0 + c1 * s + c2 * s ^ 2) ≤ s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) := by
        have hdiff : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) - s * (c0 + c1 * s + c2 * s ^ 2) =
            (s_max - s) * (c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2)) := by ring
        have hc1_lo : -(1 / 20 : ℝ) ≤ c1 := by
          have hm : (rR - 1) ^ 2 ≤ 16 := by nlinarith [hrR.2]
          have hp : 4 ≤ (rR + 1) ^ 2 := by nlinarith
          have hq_lo : 4 / 100 ≤ q_c := by rw [hq_val]; norm_num
          have hp_hi : p_c ≤ 31 / 100 := by rw [hp_val]; norm_num
          dsimp only [c1]; nlinarith
        have hc2_lo : -(1 / 8 : ℝ) ≤ c2 := by
          have hp4 : (rR + 1) ^ 4 ≤ 1296 := by
            have h1 : (rR + 1) ^ 2 ≤ 36 := by nlinarith [hrR.2]
            nlinarith
          have hm4 : 0 ≤ (rR - 1) ^ 4 := by positivity
          have hqd : q_c * dc ≤ 9 / 100000 := by rw [hq_val]; dsimp only [dc]; norm_num
          have hpd : 0 ≤ p_c * dl := by positivity
          dsimp only [c2]; nlinarith
        have hc0_lo : (6 / 100 : ℝ) ≤ c0 := by dsimp only [c0]; rw [hp_val, hq_val]; norm_num
        have hfac : 0 ≤ c0 + c1 * (s_max + s) + c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by
          have h1 : -(1 / 20 : ℝ) * (2 * s_max) ≤ c1 * (s_max + s) := by nlinarith
          have h2 : -(1 / 8 : ℝ) * (3 * s_max ^ 2) ≤ c2 * (s_max ^ 2 + s_max * s + s ^ 2) := by nlinarith
          have hsm : s_max = 1681 / 10000 := by dsimp only [s_max]; norm_num
          rw [hsm] at h1 h2; linarith
        nlinarith
      have hpoly : s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) ≤ C_slot := by
        set u : ℝ := rR - 5 / 2
        have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
        have hu_hi : u ≤ 5 / 2 := by dsimp only [u]; linarith [hrR.2]
        have hrm : rR - 1 = u + 3 / 2 := by dsimp only [u]; ring
        have hrp : rR + 1 = u + 7 / 2 := by dsimp only [u]; ring
        have hexp : C_slot - s_max * (c0 + c1 * s_max + c2 * s_max ^ 2) =
            (C_slot - s_max * (c0 + s_max * (49 / 4 * q_c / 32 - 9 / 4 * p_c / 96) +
              s_max ^ 2 * (81 / 16 * p_c * dl - 2401 / 16 * q_c * dc))) +
            (-s_max ^ 2 * (7 * q_c / 32 - 3 * p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 343 / 2 * q_c * dc)) * u +
            (-s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 147 / 2 * q_c * dc)) * u ^ 2 +
            (-s_max ^ 3 * (6 * p_c * dl - 14 * q_c * dc)) * u ^ 3 +
            (-s_max ^ 3 * (p_c * dl - q_c * dc)) * u ^ 4 := by
          dsimp only [c0, c1, c2]; rw [hrm, hrp]; ring
        set b0 := C_slot - s_max * (c0 + s_max * (49 / 4 * q_c / 32 - 9 / 4 * p_c / 96) +
          s_max ^ 2 * (81 / 16 * p_c * dl - 2401 / 16 * q_c * dc))
        set b1 := -s_max ^ 2 * (7 * q_c / 32 - 3 * p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 343 / 2 * q_c * dc)
        set b2 := -s_max ^ 2 * (q_c / 32 - p_c / 96) - s_max ^ 3 * (27 / 2 * p_c * dl - 147 / 2 * q_c * dc)
        set b3 := -s_max ^ 3 * (6 * p_c * dl - 14 * q_c * dc)
        set b4 := -s_max ^ 3 * (p_c * dl - q_c * dc)
        have hb0 : 0 ≤ b0 := by dsimp only [b0, C_slot, c0, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb1 : 0 ≤ b1 := by dsimp only [b1, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb2 : 6 / 100000 ≤ b2 := by dsimp only [b2, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb3 : -(2 / 1000000 : ℝ) ≤ b3 := by dsimp only [b3, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have hb4 : -(2 / 1000000 : ℝ) ≤ b4 := by dsimp only [b4, dl, dc, s_max]; rw [hp_val, hq_val]; norm_num
        have htail : -(18 / 1000000 : ℝ) * u ^ 2 ≤ b3 * u ^ 3 + b4 * u ^ 4 := by
          have hu3 : u ^ 3 ≤ (5 / 2 : ℝ) * u ^ 2 := by nlinarith [sq_nonneg u]
          have hu4 : u ^ 4 ≤ (25 / 4 : ℝ) * u ^ 2 := by nlinarith [sq_nonneg u]
          nlinarith [sq_nonneg u]
        nlinarith [sq_nonneg u, mul_nonneg hb1 hu_nn]
      linarith

/-- **Exact Closed-Form Contraction Certificate at `β ≤ 41 / 100` and Open-Box Row Sum `W = 90`!**
Proves `∃ C_slot > 0, (∀ rR ∈ [0, 5], slotCoeffBD β rR ≤ C_slot) ∧ 90 * C_slot < 1`
for EVERY `0 < β ≤ 41 / 100` (pure `nlinarith` / `norm_num`, ZERO `native_decide`!). -/
theorem bhatia_davis_cert_openbox_41_100 {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 41 / 100) :
    ∃ C_slot : ℝ, 0 < C_slot ∧ (∀ rR ∈ Icc (0 : ℝ) 5, slotCoeffBD β rR ≤ C_slot) ∧
      (90 : ℝ) * C_slot < 1 :=
  ⟨cSlotOpenBox41, by unfold cSlotOpenBox41; norm_num,
    bhatia_davis_cert_openbox_41_100_explicit hβ_pos hβ_le, by unfold cSlotOpenBox41; norm_num⟩

end BhatiaDavisContraction

/-! ## Section 4: Literal `OpenBox4 (2*L) (2*T)` Exponential Decay & Confinement to `β ≤ 41 / 100` -/

section OpenBox41Push

/-- General-coefficient Bhatia–Davis Dobrushin matrix on `BoxRemLink4 L T`. -/
def boxDecMatrixBD {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) [NeZero (2 * L)] [NeZero (2 * T)]
    (C_slot : ℝ) (f g : BoxRemLink4 L T) : ℝ :=
  C_slot * (boxDecWeight4 hL hT f g : ℝ)

private lemma isChordalBoxRemLip_singleLinkCond_bd {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β C_slot : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1 / 2)
    (hC_pos : 0 < C_slot) (hC_slot : ∀ rR ∈ Icc (0 : ℝ) 5, slotCoeffBD β rR ≤ C_slot)
    {F : (BoxRemLink4 L T → SU2) → ℝ} (hF_cont : Continuous F)
    {v : BoxRemLink4 L T → ℝ} (hF_lip : IsChordalBoxRemLip F v) (f : BoxRemLink4 L T) :
    IsChordalBoxRemLip (singleLinkCond (boxDecimatedAction4 β) f F)
      (dobrushinUpdate (boxDecMatrixBD (by omega) (by omega) C_slot) f v) := by
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  refine ⟨fun g => ?_, fun uR uR' g hUV => ?_⟩
  · unfold dobrushinUpdate boxDecMatrixBD
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 g) (mul_nonneg (mul_nonneg hC_pos.le (Nat.cast_nonneg _)) (hF_lip.1 f))
  · unfold dobrushinUpdate
    by_cases hgf : g = f
    · simp only [hgf, ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update uR f u = Function.update uR' f u := fun u => by
        funext x; by_cases hx : x = f
        · subst hx; simp
        · simp [Function.update, hx, hUV x (hgf ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [hgf, ↓reduceIte]
      rw [singleLinkCond_boxDecimatedAction4_eq hL hT β f F uR,
          singleLinkCond_boxDecimatedAction4_eq hL hT β f F uR']
      set RU : Fin 6 → Fin 4 → ℝ := fun k => boxSlotRtilde hL1 hT1 f uR k
      set RV : Fin 6 → Fin 4 → ℝ := fun k => boxSlotRtilde hL1 hT1 f uR' k
      set fU : SU2 → ℝ := fun u => F (Function.update uR f u)
      set fV : SU2 → ℝ := fun u => F (Function.update uR' f u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = f
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      let ΦU : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RU k j)))
      let ΦV : SU2 → ℝ := fun u => ∑ k : Fin 6, Real.log (su2Z (fun j => β * (u.1 j + RV k j)))
      have hΦU_cont : Continuous ΦU := continuous_finset_sum_dp _ fun k _ =>
        (continuous_su2Z_of_continuous' fun j => continuous_const.mul ((continuous_su2_coord_sf j).add continuous_const)).log
          fun u => (su2Z_pos_local _).ne'
      have hZpos : 0 < su2TiltedZ ΦU := su2TiltedZ_pos hΦU_cont
      have hterm1 : |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| ≤ v g * su2ChordDist (uR g) (uR' g) := by
        unfold su2TiltedExpect
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (ΦU u)) su2Haar :=
          (hfU_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (ΦU u)) su2Haar :=
          (hfV_cont.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos, ← integral_sub hiU hiV,
          show (fun u : SU2 => fU u * Real.exp (ΦU u) - fV u * Real.exp (ΦU u)) =
            fun u => (fU u - fV u) * Real.exp (ΦU u) by funext u; ring]
        calc |∫ u, (fU u - fV u) * Real.exp (ΦU u) ∂su2Haar|
            ≤ ∫ u, |(fU u - fV u) * Real.exp (ΦU u)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u, (v g * su2ChordDist (uR g) (uR' g)) * Real.exp (ΦU u) ∂su2Haar :=
              integral_mono
                (((hfU_cont.sub hfV_cont).mul hΦU_cont.rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul hΦU_cont.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                fun u => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  have := hF_lip.2 (Function.update uR f u) (Function.update uR' f u) g fun x hx => by
                    by_cases hxf : x = f
                    · subst hxf; simp
                    · simp [Function.update, hxf, hUV x hx]
                  simpa [Function.update, hgf] using this
          _ = v g * su2ChordDist (uR g) (uR' g) * su2TiltedZ ΦU := by unfold su2TiltedZ; rw [MeasureTheory.integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v f * su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update uR' f u) (Function.update uR' f w) f fun x hx => by simp [Function.update, hx]
        simpa [Function.update] using this
      have hw1 := decimated_singleLink_chordal_w1_bhatia_davis_scaled hβ_pos hβ_le hC_slot RV RU
        (fun k => qnormSq_boxSlotRtilde_le_25 hL1 hT1 f uR' k)
        (fun k => qnormSq_boxSlotRtilde_le_25 hL1 hT1 f uR k) (hF_lip.1 f) hfV_lip
      have hsum_R : ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) ≤
          (boxDecWeight4 hL1 hT1 f g : ℝ) * su2ChordDist (uR g) (uR' g) := by
        unfold boxDecWeight4; simp only [hgf, ↓reduceIte, Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => boxSlotRtilde_diff_le_boxDecWeightSlot hL1 hT1 f g hgf uR uR' hUV k
      have hterm2 : |su2TiltedExpect ΦU fV - su2TiltedExpect ΦV fV| ≤
          boxDecMatrixBD hL1 hT1 C_slot f g * v f * su2ChordDist (uR g) (uR' g) := by
        unfold boxDecMatrixBD
        calc |su2TiltedExpect ΦU fV - su2TiltedExpect ΦV fV|
            ≤ C_slot * v f * ∑ k : Fin 6, Real.sqrt (qnormSq (RU k - RV k)) := hw1
          _ ≤ C_slot * v f * ((boxDecWeight4 hL1 hT1 f g : ℝ) * su2ChordDist (uR g) (uR' g)) :=
              mul_le_mul_of_nonneg_left hsum_R (mul_nonneg hC_pos.le (hF_lip.1 f))
          _ = C_slot * (boxDecWeight4 hL1 hT1 f g : ℝ) * v f * su2ChordDist (uR g) (uR' g) := by ring
      calc |su2TiltedExpect ΦU fU - su2TiltedExpect ΦV fV|
          = |(su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV) + (su2TiltedExpect ΦU fV - su2TiltedExpect ΦV fV)| := by ring_nf
        _ ≤ |su2TiltedExpect ΦU fU - su2TiltedExpect ΦU fV| + |su2TiltedExpect ΦU fV - su2TiltedExpect ΦV fV| := abs_add_le _ _
        _ ≤ v g * su2ChordDist (uR g) (uR' g) +
              boxDecMatrixBD hL1 hT1 C_slot f g * v f * su2ChordDist (uR g) (uR' g) := add_le_add hterm1 hterm2
        _ = (v g + boxDecMatrixBD hL1 hT1 C_slot f g * v f) * su2ChordDist (uR g) (uR' g) := by ring

/-- **Explicit Bhatia–Davis Open-Box Contraction Factor `alphaOpenBox41 = 90 * (1/90 - 1/1000000) < 1`**:
Uniform exponential decay across ALL `0 < β ≤ 41 / 100` (`+13.9%` past `9/25 = 0.36`, zero computer assistance)! -/
def alphaOpenBox41 : ℝ := 90 * (1 / 90 - 1 / 1000000)

lemma alphaOpenBox41_pos : 0 < alphaOpenBox41 := by unfold alphaOpenBox41; norm_num
lemma alphaOpenBox41_lt_one : alphaOpenBox41 < 1 := by unfold alphaOpenBox41; norm_num

private lemma continuous_boxDecStapleSum4_coord_sf {L T : ℕ} [NeZero (2 * L)] [NeZero (2 * T)]
    (e : BoxDecLink4 L T) (k : Fin 4) :
    Continuous (fun uR : BoxRemLink4 L T → SU2 => boxDecStapleSum4 uR e k) := by
  unfold boxDecStapleSum4 boxOpenStapleSum4
  have hm : Continuous (fun uR : BoxRemLink4 L T → SU2 => mergeBox4 (fun _ => 1) uR) :=
    continuous_mergeBox4.comp ((continuous_const (y := (fun _ : BoxDecLink4 L T => (1 : SU2)))).prodMk continuous_id)
  split_ifs
  · refine continuous_finset_sum_dp _ fun ν _ => Continuous.add ?_ ?_
    · split_ifs
      · have h1 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (e.1.1.1, ν)) :=
          continuous_apply (e.1.1.1, ν)
        have h2 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (stepSite4 e.1.1.1 ν, e.1.1.2)) :=
          continuous_apply (stepSite4 e.1.1.1 ν, e.1.1.2)
        have h3 : Continuous (fun U : Config4 (2 * L) (2 * T) => (U (stepSite4 e.1.1.1 e.1.1.2, ν))⁻¹) :=
          ContinuousInv.continuous_inv.comp (continuous_apply (stepSite4 e.1.1.1 e.1.1.2, ν))
        have hfwd : Continuous (fun U : Config4 (2 * L) (2 * T) => (fwdStaple4 U e.1.1.1 e.1.1.2 ν).1 k) :=
          (continuous_su2_coord_sf k).comp ((h1.mul h2).mul h3)
        exact hfwd.comp hm
      · exact continuous_const
    · split_ifs
      · have h1 : Continuous (fun U : Config4 (2 * L) (2 * T) => (U (backSite4 e.1.1.1 ν, ν))⁻¹) :=
          ContinuousInv.continuous_inv.comp (continuous_apply (backSite4 e.1.1.1 ν, ν))
        have h2 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (backSite4 e.1.1.1 ν, e.1.1.2)) :=
          continuous_apply (backSite4 e.1.1.1 ν, e.1.1.2)
        have h3 : Continuous (fun U : Config4 (2 * L) (2 * T) => U (stepSite4 (backSite4 e.1.1.1 ν) e.1.1.2, ν)) :=
          continuous_apply (stepSite4 (backSite4 e.1.1.1 ν) e.1.1.2, ν)
        have hbwd : Continuous (fun U : Config4 (2 * L) (2 * T) => (bwdStaple4 U e.1.1.1 e.1.1.2 ν).1 k) :=
          (continuous_su2_coord_sf k).comp ((h1.mul h2).mul h3)
        exact hbwd.comp hm
      · exact continuous_const
  · exact continuous_const

/-- **UNCONDITIONAL LITERAL `OpenBox4 (2*L) (2*T)` DOUBLE-PERFECT EXPONENTIAL DECAY TO `β ≤ 41 / 100 = 0.41`:**
Extends `openBox4_double_perfect_strong_coupling_decay` strictly past `9/25 = 0.36` to ALL `0 < β ≤ 41 / 100`! -/
theorem openBox4_double_perfect_strong_coupling_decay_41_div_100 (L T : ℕ) [NeZero (2 * L)] [NeZero (2 * T)]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 41 / 100)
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
        Real.exp (-((-Real.log alphaOpenBox41) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ)) := by
  rw [openBoxCov4_double_decimation (by omega) (by omega) β hF_cont hG_cont hF_gi hG_gi hF_eq hG_eq]
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  have hβ_half : β ≤ 1 / 2 := hβ_le.trans (by norm_num)
  have hCs_pos : 0 < cSlotOpenBox41 := by unfold cSlotOpenBox41; norm_num
  have hCs_bound : ∀ rR ∈ Icc (0 : ℝ) 5, slotCoeffBD β rR ≤ cSlotOpenBox41 :=
    bhatia_davis_cert_openbox_41_100_explicit hβ_pos hβ_le
  set S : (BoxRemLink4 L T → SU2) → ℝ := boxDecimatedAction4 β
  have hS_cont : Continuous S := continuous_finset_sum_dp _ fun e _ =>
    (continuous_su2Z_of_continuous' fun k => continuous_const.mul (continuous_boxDecStapleSum4_coord_sf e k)).log
      fun uR => (su2Z_pos_local _).ne'
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U, |FR U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hFR_cont.abs.continuousOn
    exact ⟨|FR U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hG_bd : ∃ MG : ℝ, ∀ U, |GR U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hGR_cont.abs.continuousOn
    exact ⟨|GR U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : BoxRemLink4 L T → BoxRemLink4 L T → ℝ := boxDecMatrixBD hL1 hT1 cSlotOpenBox41
  let α : ℝ := alphaOpenBox41
  have hα_pos : 0 < α := alphaOpenBox41_pos
  have hα_lt : α < 1 := alphaOpenBox41_lt_one
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by
    unfold C boxDecMatrixBD; exact mul_nonneg hCs_pos.le (Nat.cast_nonneg _)
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C boxDecMatrixBD boxDecWeight4; simp
  have hC_sum : ∀ e, ∑ e' : BoxRemLink4 L T, C e e' ≤ α := fun e => by
    unfold C boxDecMatrixBD; rw [← Finset.mul_sum]
    have h90 := sum_boxDecWeight4_le_90 hL1 hT1 e
    have hmul := mul_le_mul_of_nonneg_left h90 hCs_pos.le
    have heq : cSlotOpenBox41 * 90 = α := by unfold cSlotOpenBox41 α alphaOpenBox41; ring
    linarith
  let d : BoxRemLink4 L T → ℝ := fun e => (boxLinkSetDist4 A hA e : ℝ) / 2
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : boxDecWeight4 hL1 hT1 e e' ≠ 0 := by
      intro h0; apply hne; unfold C boxDecMatrixBD; simp [h0]
    have h2 : boxSiteDist4 e.1.1.1 e'.1.1.1 ≤ 2 := boxSiteDist4_le_two_of_boxDecWeight4_ne_zero hL1 hT1 e e' hm_ne
    have hnat : boxLinkSetDist4 A hA e' ≤ boxLinkSetDist4 A hA e + 2 := by
      obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hA (fun a => boxSiteDist4 a.1.1.1 e.1.1.1)
      have hle : boxLinkSetDist4 A hA e' ≤ boxSiteDist4 a.1.1.1 e'.1.1.1 :=
        Finset.inf'_le (fun a : BoxRemLink4 L T => boxSiteDist4 a.1.1.1 e'.1.1.1) ha
      have htri := boxSiteDist4_triangle a.1.1.1 e.1.1.1 e'.1.1.1
      change boxLinkSetDist4 A hA e' ≤ _
      have heq' : boxLinkSetDist4 A hA e = boxSiteDist4 a.1.1.1 e.1.1.1 := heq
      omega
    have hreal : (boxLinkSetDist4 A hA e' : ℝ) ≤ (boxLinkSetDist4 A hA e : ℝ) + 2 := by exact_mod_cast hnat
    dsimp only [d]; linarith
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (BoxRemLink4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hsweep : ∀ n : ℕ, ∃ (Fn : (BoxRemLink4 L T → SU2) → ℝ) (vn : BoxRemLink4 L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsChordalBoxRemLip Fn vn ∧
      (∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * vn e ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧ gibbsCov S FR GR = gibbsCov S Fn GR := by
    intro n; induction n with
    | zero => exact ⟨FR, v, hFR_cont, hMF, hFR_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1, continuous_singleLinkCond_gen hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isChordalBoxRemLip_singleLinkCond_bd hL hT hβ_pos hβ_half hCs_pos hCs_bound hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap, ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar <;> simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ heStar_mem]
              simp only [↓reduceIte]
              have hC_rest : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                have h1 : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                    ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar :=
                  Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
                rw [h1, Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                exact Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            linarith [mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)]
          have hcard_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
          have havg : ∑ e' ∈ rest, vn e' ≤ (max rest.card 1 : ℝ) * vn eStar := by
            calc ∑ e' ∈ rest, vn e' ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum heStar_max
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left rest.card 1) (hFn_lip.1 eStar)
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar :=
            (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [hcov]; symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hGR_cont.measurable hG_bd eStar fun U u => hGR_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  let D : ℝ := (boxLinkFinsetDist4 A B hA hB : ℝ) / 2
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]
    have hnat : boxLinkFinsetDist4 A B hA hB ≤ boxLinkSetDist4 A hA e :=
      Finset.inf'_le (fun b => boxLinkSetDist4 A hA b) he
    have hreal : (boxLinkFinsetDist4 A B hA hB : ℝ) ≤ (boxLinkSetDist4 A hA e : ℝ) := by exact_mod_cast hnat
    linarith
  have hstep_n : ∀ n : ℕ, |gibbsCov S FR GR| ≤
      2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : BoxRemLink4 L T → SU2 := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hGR_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : BoxRemLink4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have habs_le : ∀ U : BoxRemLink4 L T → SU2, |Fn U - Fn U0| ≤ 2 * ∑ e : BoxRemLink4 L T, vn e := fun U => by
      have hlip : IsLinkLip Fn (fun e => 2 * vn e) := ⟨fun e => mul_nonneg (by norm_num) (hFn_lip.1 e),
        fun U' V' e hUV => (hFn_lip.2 U' V' e hUV).trans (by
          have h2 : su2ChordDist (U' e) (V' e) ≤ 2 := by
            unfold su2ChordDist su2ChordSq; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
            have hcs := qdot_sq_le (U' e).1 (V' e).1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
            have hge : -1 ≤ qdot (U' e).1 (V' e).1 := by nlinarith
            have hexp : qnormSq ((U' e).1 - (V' e).1) = qnormSq (U' e).1 + qnormSq (V' e).1 - 2 * qdot (U' e).1 (V' e).1 := by
              unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
            rw [hexp, qnormSq_su2, qnormSq_su2]; linarith
          nlinarith [hFn_lip.1 e])⟩
      calc |Fn U - Fn U0| ≤ ∑ e : BoxRemLink4 L T, 2 * vn e := hlip.abs_sub_le U U0
        _ = 2 * ∑ e : BoxRemLink4 L T, vn e := (Finset.mul_sum _ _ _).symm
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hGR_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hGR_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : BoxRemLink4 L T, vn e := habs_le U
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) := mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hFR_lip.1 e)) (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hFR_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop (nhds (2 * ((∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : BoxRemLink4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        dsimp only [d]
        have h0 : boxLinkSetDist4 A hA e = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact (Finset.inf'_le (fun a => boxSiteDist4 a.1.1.1 e.1.1.1) he).trans (by simp [boxSiteDist4_self])
        rw [h0, Nat.cast_zero, zero_div, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  have hexp_eq : -lam * D = -((-Real.log alphaOpenBox41) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ) := by
    dsimp only [lam, α, D]; ring
  rw [hexp_eq] at hle
  calc |gibbsCov S FR GR|
      ≤ 2 * ((∑ e ∈ A, v e) * Real.exp (-((-Real.log alphaOpenBox41) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ))) * oscG := hle
    _ = 2 * (∑ e ∈ A, v e) * oscG * Real.exp (-((-Real.log alphaOpenBox41) / 2) * (boxLinkFinsetDist4 A B hA hB : ℝ)) := by ring

end OpenBox41Push

end YMMassGap.NonabelianRigidity
