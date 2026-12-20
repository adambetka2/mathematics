module

public import gromov.freedom.multiplicity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Critical Dimension `q = s_n`: Complete Resolution at `(1, 1)` and `(2, 3)`

The existing dichotomy theorems (`Bendings.dichotomy`, `Freedom.dichotomy`,
`Freedom.multiplicity`) explicitly exclude the critical dimension `q = slots n`.
This module settles the first two critical cases `(1, 1)` (`q = s_1 = 1`) and `(2, 3)`
(`q = s_2 = 3`), proving:

1. **Critical case `(n, q) = (1, 1)`**:
   - No compact nonempty smooth 1-manifold immerses in `ℝ¹` (`not_exists_immersion_compact_one`).
   - Every smooth immersion `X : M → ℝ¹` on any connected smooth 1-manifold `M` is
     simultaneously `KernelRigid 1 X`, `Global 1 X`, `Unique 1 X`, `Anchored 1 X`, and
     `Vanishes 1 X` (so all five rigidity predicates hold `Typically 1`, while `Extends 1`,
     `Abundant 1`, and `Many 1 univ` all fail `Typically 1`).
   - On `M = ℝ¹`, **BOTH** `Infinitesimal 1 U` AND strong Whitney **`LocallyOpen 1 U` FAIL**
     for every nonempty subset `U ⊆ {X | Immersion 1 X}` (`not_infinitesimal_one_one_real`,
     `not_locallyOpen_one_one_real`), because a fast-decaying strong Whitney `C¹` tolerance
     forces constant shifts at `±∞` to vanish, obstructing any positive local metric bump.
   - By contrast, **compact-set (weak `C^∞`) openness HOLDS** (`compact_open_one_one_real`)
     via explicit quadrature `Y(x) = X(0) + ∫₀^{x 0} σ √(h(t)) dt` — proving the exact
     topological separation between weak `C^∞` openness and strong Whitney `LocallyOpen` at `q = s_1`.

2. **Critical case `(n, q) = (2, 3)`** (mixed elliptic / hyperbolic phase):
   - **Darboux rotation-field rigidity** on an entire `C²`-open neighborhood of the convex
     paraboloid `X₊(x, y) = (x, y, (x² + y²) / 2)` in `C^∞(ℝ², ℝ³)`: every smooth bending
     supported in `[-1, 1]²` vanishes identically (`darboux_convex_bending_zero`,
     `paraboloid_window_no_compact_bending`), disproving `Typically 2 (Abundant 2)`,
     `Typically 2 (Extends 2)`, and generic `Paths.Germs 2` at `(2, 3)`.
   - **Elliptic separation at `paraboloid`**: via Cauchy–Riemann reduction and the complex
     identity theorem, `Vanishes 2 paraboloid` HOLDS, yet `¬ KernelRigid 2 paraboloid`
     (witnessed by `V(x, y) = (-2 x³, 2 y³, 3 x² - 3 y²)`), proving `Vanishes ⇏ KernelRigid`
     at `q = s_2`.
   - **Hyperbolic separation at `saddle (x, y) = (x, y, x y)`**: every compactly supported
     bending vanishes (`saddle_compact_bending_zero`, hence `¬ Abundant 2 saddle` and
     `¬ Extends 2 saddle`), yet characteristic waves supported in a half-plane violate
     `Vanishes 2 saddle`, and `V(x, y) = (-4 x³ y, -2 x⁴, 4 x³)` violates `KernelRigid 2 saddle`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Gromov.Freedom.Critical

open scoped ContDiff Manifold Classical
open Filter Topology Set Metric MeasureTheory Matrix
open Gromov Gromov.Targets Gromov.Rigidity Gromov.Unification Gromov.Bendings
  Gromov.Freedom Gromov.Jets Gromov.Jets.RealChart Gromov.Compare

/-! ### 1. Critical Dimension `(n, q) = (1, 1)`: Total Rigidity + `LocallyOpen ⇏ Infinitesimal` -/

section DimOneOne

private lemma contDiff_vec1 : ContDiff ℝ ∞ (fun t : ℝ => (![t] : R 1)) :=
  contDiff_pi.mpr fun i => by
    have heq : (fun t : ℝ => (![t] : R 1) i) = id := funext fun t => by rw [Fin.eq_zero i]; rfl
    rw [heq]; exact contDiff_id

/-- Helper: a locally constant function on a connected open set `O` is constant on `O`. -/
private lemma const_on_connected_of_locally_const {M α : Type*} [TopologicalSpace M]
    {O : Set M} (hO : IsOpen O) (hconn : IsConnected O) {f : M → α}
    (hloc : ∀ z ∈ O, ∃ U ∈ 𝓝 z, ∀ w ∈ U, f w = f z) :
    ∃ a : α, ∀ z ∈ O, f z = a := by
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  refine ⟨f z₀, fun z hz => ?_⟩
  let S : Set M := {w ∈ O | f w = f z₀}
  let T : Set M := {w ∈ O | f w ≠ f z₀}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun w ⟨hwO, hwS⟩ => by
    obtain ⟨U, hU, hUw⟩ := hloc w hwO
    filter_upwards [hO.mem_nhds hwO, hU] with u huO huU
    exact ⟨huO, (hUw u huU).trans hwS⟩
  have hT_open : IsOpen T := isOpen_iff_mem_nhds.mpr fun w ⟨hwO, hwT⟩ => by
    obtain ⟨U, hU, hUw⟩ := hloc w hwO
    filter_upwards [hO.mem_nhds hwO, hU] with u huO huU
    exact ⟨huO, fun h => hwT ((hUw u huU).symm.trans h)⟩
  have hsub : O ⊆ S ∪ T := fun w hw => by
    by_cases h : f w = f z₀
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have hS_ne : (O ∩ S).Nonempty := ⟨z₀, hz₀, hz₀, rfl⟩
  by_contra hne
  have hT_ne : (O ∩ T).Nonempty := ⟨z, hz, hz, hne⟩
  obtain ⟨w, _, hwS, hwT⟩ := hconn.2 S T hS_open hT_open hsub hS_ne hT_ne
  exact hwT.2 hwS.2

/-- Helper: on `R 1`, an injective linear map `L : R 1 →L[ℝ] R 1` has `L (basisVector 0) 0 ≠ 0`. -/
private lemma r1_injective_ne_zero {L : R 1 →L[ℝ] R 1} (h : Function.Injective L) :
    L (basisVector 0) 0 ≠ 0 := by
  intro h0
  have hv : L (basisVector 0) = 0 := funext fun i => by rw [Fin.eq_zero i]; exact h0
  have heq : basisVector (0 : Fin 1) = 0 := h (hv.trans (map_zero L).symm)
  have h1 : (1 : ℝ) = 0 := by simpa [basisVector] using congrFun heq 0
  norm_num at h1

/-- Helper: on `R 1`, `linearized X V c x = 0` with `Immersion 1 X` forces `fderiv ℝ (localMap V c) x = 0`. -/
private lemma r1_linearized_zero_fderiv_zero {M : Type} [TopologicalSpace M] [ChartedSpace (R 1) M]
    {X V : M → R 1} (hX : Immersion 1 X) {c : Chart 1 M} {x : R 1} (hx : x ∈ c.val.target)
    (hlin : linearized X V c x = 0) :
    fderiv ℝ (localMap V c) x = 0 := by
  have h00 := congrFun (congrFun hlin 0) 0
  change ∑ r : Fin 1, (partialMap X c x 0 r * partialMap V c x 0 r +
      partialMap X c x 0 r * partialMap V c x 0 r) = 0 at h00
  simp only [Fin.sum_univ_one] at h00
  have hXne : partialMap X c x 0 0 ≠ 0 := r1_injective_ne_zero (hX.2 c x hx)
  have hV0 : partialMap V c x 0 0 = 0 := by
    have : 2 * partialMap X c x 0 0 * partialMap V c x 0 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hXne)
  ext v r
  have hv : v = v 0 • basisVector 0 := funext fun i => by rw [Fin.eq_zero i]; simp [basisVector]
  rw [Fin.eq_zero r, hv, map_smul, Pi.smul_apply, smul_eq_mul]
  change v 0 * partialMap V c x 0 0 = 0
  rw [hV0, mul_zero]

/-- On ANY smooth 1-manifold `M`, every smooth immersion `X : M → ℝ¹` is `KernelRigid 1 X`:
every local bending on a connected open set is constant (a `1 × 1` skew Killing field has `A = 0`). -/
theorem kernelRigid_one_one {M : Type} [TopologicalSpace M] [ChartedSpace (R 1) M]
    {X : M → R 1} (hX : Immersion 1 X) : KernelRigid 1 X := by
  intro O hO hconn V
  constructor
  · intro hbend
    have hloc : ∀ z ∈ O, ∃ U ∈ 𝓝 z, ∀ w ∈ U, V w = V z := by
      intro z hz
      let c : Chart 1 M := ⟨chartAt (R 1) z, chart_mem_atlas (R 1) z⟩
      have hzs : z ∈ c.val.source := mem_chart_source (R 1) z
      let x₀ : R 1 := c.val z
      have hx₀ : x₀ ∈ c.val.target := c.val.map_source hzs
      have hopen_pre : IsOpen (c.val.target ∩ c.val.symm ⁻¹' O) :=
        c.val.continuousOn_symm.isOpen_inter_preimage c.val.open_target hO
      have hx₀_pre : x₀ ∈ c.val.target ∩ c.val.symm ⁻¹' O := ⟨hx₀, by simpa [x₀, c.val.left_inv hzs] using hz⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_pre x₀ hx₀_pre
      have hconst_ball : ∀ y ∈ ball x₀ r, localMap V c y = localMap V c x₀ := by
        intro y hy
        apply (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        · intro u hu
          have hu_in := hball hu
          exact ((hbend c u hu_in.1 hu_in.2).1.differentiableAt (by simp)).differentiableWithinAt
        · intro u hu
          have hu_in := hball hu
          rw [fderivWithin_of_isOpen isOpen_ball hu]
          exact r1_linearized_zero_fderiv_zero hX hu_in.1 (hbend c u hu_in.1 hu_in.2).2
        · exact hy
        · exact mem_ball_self hr
      refine ⟨c.val.source ∩ c.val ⁻¹' ball x₀ r, ?_, fun w hw => ?_⟩
      · exact (c.val.continuousOn.isOpen_inter_preimage c.val.open_source isOpen_ball).mem_nhds
          ⟨hzs, mem_ball_self hr⟩
      · have heq := hconst_ball (c.val w) hw.2
        simpa [localMap, x₀, c.val.left_inv hw.1, c.val.left_inv hzs] using heq
    obtain ⟨b, hb⟩ := const_on_connected_of_locally_const hO hconn hloc
    exact ⟨0, b, by simp, fun z hz => by simp [hb z hz]⟩
  · rintro ⟨A, b, hA, hV⟩ c x hx hO_mem
    have hA0 : A = 0 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      have h := congrFun (congrFun hA 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simp only [Matrix.zero_apply]
      linarith
    have hev : localMap V c =ᶠ[𝓝 x] fun _ => b := by
      have hopen_pre : IsOpen (c.val.target ∩ c.val.symm ⁻¹' O) :=
        c.val.continuousOn_symm.isOpen_inter_preimage c.val.open_target hO
      filter_upwards [hopen_pre.mem_nhds ⟨hx, hO_mem⟩] with y hy
      simp [localMap, hV (c.val.symm y) hy.2, hA0]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
    funext i j
    have hfd : fderiv ℝ (localMap V c) x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    change ∑ r : Fin 1, (partialMap X c x i r * (fderiv ℝ (localMap V c) x (basisVector j) r) +
        partialMap X c x j r * (fderiv ℝ (localMap V c) x (basisVector i) r)) = 0
    simp [hfd]

/-- On ANY smooth 1-manifold `M`, every smooth immersion `X : M → ℝ¹` is globally rigid (`Global 1 X`). -/
theorem global_one_one {M : Type} [TopologicalSpace M] [ChartedSpace (R 1) M]
    {X : M → R 1} (hX : Immersion 1 X) : Global 1 X := by
  intro V hV hconn Y hY
  have hsign_val : ∀ z ∈ V, ∃ (ε : ℝ) (U : Set M), (ε = 1 ∨ ε = -1) ∧ U ∈ 𝓝 z ∧
      ∀ w ∈ U, Y w - ε • X w = Y z - ε • X z := by
    intro z hz
    let c : Chart 1 M := ⟨chartAt (R 1) z, chart_mem_atlas (R 1) z⟩
    have hzs : z ∈ c.val.source := mem_chart_source (R 1) z
    let x₀ : R 1 := c.val z
    have hx₀ : x₀ ∈ c.val.target := c.val.map_source hzs
    have hopen_pre : IsOpen (c.val.target ∩ c.val.symm ⁻¹' V) :=
      c.val.continuousOn_symm.isOpen_inter_preimage c.val.open_target hV
    have hx₀_pre : x₀ ∈ c.val.target ∩ c.val.symm ⁻¹' V := ⟨hx₀, by simpa [x₀, c.val.left_inv hzs] using hz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_pre x₀ hx₀_pre
    let gX : R 1 → ℝ := fun u => partialMap X c u 0 0
    let gY : R 1 → ℝ := fun u => partialMap Y c u 0 0
    have hgX_ne : ∀ u ∈ ball x₀ r, gX u ≠ 0 := fun u hu => r1_injective_ne_zero (hX.2 c u (hball hu).1)
    have hsq_eq : ∀ u ∈ ball x₀ r, gY u ^ 2 = gX u ^ 2 := fun u hu => by
      have hm := congrFun (congrFun (hY c u (hball hu).1 (hball hu).2).2 0) 0
      change ∑ k : Fin 1, partialMap Y c u 0 k * partialMap Y c u 0 k =
          ∑ k : Fin 1, partialMap X c u 0 k * partialMap X c u 0 k at hm
      simp only [Fin.sum_univ_one] at hm
      simpa only [sq, gX, gY] using hm
    let ratio : R 1 → ℝ := fun u => gY u / gX u
    have hratio_sq : ∀ u ∈ ball x₀ r, ratio u = 1 ∨ ratio u = -1 := fun u hu => by
      have h1 : (ratio u) ^ 2 = 1 := by
        dsimp only [ratio]
        rw [div_pow, hsq_eq u hu, div_self (pow_ne_zero 2 (hgX_ne u hu))]
      exact sq_eq_one_iff.mp h1
    have hratio_cont : ContinuousOn ratio (ball x₀ r) := by
      have hcX : ContinuousOn gX (ball x₀ r) := fun u hu =>
        ((continuous_apply 0).continuousAt.comp
          (((ContinuousLinearMap.apply ℝ (R 1) (basisVector 0)).continuous.continuousAt).comp
            ((((hX.1 c).contDiffAt (c.val.open_target.mem_nhds (hball hu).1)).fderiv_right
              (m := (1 : ℕ∞)) (by norm_num)).continuousAt))).continuousWithinAt
      have hcY : ContinuousOn gY (ball x₀ r) := fun u hu =>
        ((continuous_apply 0).continuousAt.comp
          (((ContinuousLinearMap.apply ℝ (R 1) (basisVector 0)).continuous.continuousAt).comp
            (((hY c u (hball hu).1 (hball hu).2).1.fderiv_right
              (m := (1 : ℕ∞)) (by norm_num)).continuousAt))).continuousWithinAt
      exact hcY.div hcX hgX_ne
    let ε : ℝ := ratio x₀
    have hε_pm : ε = 1 ∨ ε = -1 := hratio_sq x₀ (mem_ball_self hr)
    have hratio_const : ∀ u ∈ ball x₀ r, ratio u = ε := by
      have himg_conn : IsPreconnected (ratio '' ball x₀ r) :=
        (convex_ball x₀ r).isPreconnected.image ratio hratio_cont
      intro u hu
      by_contra hne
      have h1 : ε ∈ ratio '' ball x₀ r := ⟨x₀, mem_ball_self hr, rfl⟩
      have h2 : ratio u ∈ ratio '' ball x₀ r := ⟨u, hu, rfl⟩
      have hsep : ratio '' ball x₀ r ⊆ Iio (0 : ℝ) ∪ Ioi (0 : ℝ) := by
        rintro _ ⟨v, hv, rfl⟩
        rcases hratio_sq v hv with hv1 | hvm1
        · exact Or.inr (by rw [hv1]; norm_num)
        · exact Or.inl (by rw [hvm1]; norm_num)
      have hlt_or : (ε < 0 ∧ 0 < ratio u) ∨ (0 < ε ∧ ratio u < 0) := by
        rcases hε_pm with hε1 | hεm1 <;> rcases hratio_sq u hu with hu1 | hum1
        · exact (hne (hu1.trans hε1.symm)).elim
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact (hne (hum1.trans hεm1.symm)).elim
      have hneg_ne : (ratio '' ball x₀ r ∩ Iio (0 : ℝ)).Nonempty := by
        rcases hlt_or with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact ⟨ε, h1, h1'⟩
        · exact ⟨ratio u, h2, h2'⟩
      have hpos_ne : (ratio '' ball x₀ r ∩ Ioi (0 : ℝ)).Nonempty := by
        rcases hlt_or with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact ⟨ratio u, h2, h2'⟩
        · exact ⟨ε, h1, h1'⟩
      obtain ⟨t, _, ht1, ht2⟩ := himg_conn (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi hsep hneg_ne hpos_ne
      linarith [Set.mem_Iio.mp ht1, Set.mem_Ioi.mp ht2]
    have hconst_ball : ∀ u ∈ ball x₀ r,
        localMap Y c u - ε • localMap X c u = localMap Y c x₀ - ε • localMap X c x₀ := by
      intro u hu
      exact (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun w => localMap Y c w - ε • localMap X c w)
        (fun v hv => by
          have hv_in := hball hv
          have hdY := (hY c v hv_in.1 hv_in.2).1.differentiableAt (by simp)
          have hdX := ((hX.1 c).contDiffAt (c.val.open_target.mem_nhds hv_in.1)).differentiableAt (by simp)
          exact (hdY.sub (hdX.const_smul ε)).differentiableWithinAt)
        (fun v hv => by
          have hv_in := hball hv
          rw [fderivWithin_of_isOpen isOpen_ball hv]
          have hdY := (hY c v hv_in.1 hv_in.2).1.differentiableAt (by simp)
          have hdX := ((hX.1 c).contDiffAt (c.val.open_target.mem_nhds hv_in.1)).differentiableAt (by simp)
          have hsub : fderiv ℝ (fun w => localMap Y c w - ε • localMap X c w) v =
              fderiv ℝ (localMap Y c) v - ε • fderiv ℝ (localMap X c) v :=
            (hdY.hasFDerivAt.sub (hdX.hasFDerivAt.const_smul ε)).fderiv
          rw [hsub]
          ext w r_idx
          have hw : w = w 0 • basisVector 0 := funext fun i => by rw [Fin.eq_zero i]; simp [basisVector]
          rw [Fin.eq_zero r_idx, hw, map_smul, Pi.smul_apply, smul_eq_mul]
          change w 0 * (gY v - ε * gX v) = 0
          have hr_eq : gY v = ε * gX v := by
            have := hratio_const v hv
            dsimp only [ratio] at this
            exact (div_eq_iff (hgX_ne v hv)).mp this
          rw [hr_eq, sub_self, mul_zero])
        hu (mem_ball_self hr)
    refine ⟨ε, c.val.source ∩ c.val ⁻¹' ball x₀ r, hε_pm, ?_, fun w hw => ?_⟩
    · exact (c.val.continuousOn.isOpen_inter_preimage c.val.open_source isOpen_ball).mem_nhds
        ⟨hzs, mem_ball_self hr⟩
    · have heq := hconst_ball (c.val w) hw.2
      simpa [localMap, x₀, c.val.left_inv hw.1, c.val.left_inv hzs] using heq
  -- `X` is nonconstant on every neighborhood of every point (since `X` is an immersion).
  have hX_nonconst : ∀ z : M, ∀ U ∈ 𝓝 z, ∃ w ∈ U, X w ≠ X z := by
    intro z U hU
    let c : Chart 1 M := ⟨chartAt (R 1) z, chart_mem_atlas (R 1) z⟩
    have hzs : z ∈ c.val.source := mem_chart_source (R 1) z
    let x₀ : R 1 := c.val z
    have hx₀ : x₀ ∈ c.val.target := c.val.map_source hzs
    have hU' : c.val.symm ⁻¹' U ∈ 𝓝 x₀ :=
      (c.val.continuousOn_symm.continuousAt (c.val.open_target.mem_nhds hx₀))
        (by simpa [x₀, c.val.left_inv hzs] using hU)
    by_contra hall
    push Not at hall
    have hev : localMap X c =ᶠ[𝓝 x₀] fun _ => X z := by
      filter_upwards [hU'] with y hy
      exact hall (c.val.symm y) hy
    have hfd : fderiv ℝ (localMap X c) x₀ = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have hne := r1_injective_ne_zero (hX.2 c x₀ hx₀)
    simp [hfd] at hne
  -- Step 1: The local sign `signAt z` is locally constant on `V`, hence constant `= ε₀`!
  let signAt : M → ℝ := fun z =>
    if hz : z ∈ V then Classical.choose (hsign_val z hz) else 1
  have hsign_spec (z : M) (hz : z ∈ V) :
      (signAt z = 1 ∨ signAt z = -1) ∧
      ∃ U ∈ 𝓝 z, ∀ w ∈ U, Y w - signAt z • X w = Y z - signAt z • X z := by
    have hs : signAt z = Classical.choose (hsign_val z hz) := by simp [signAt, hz]
    rw [hs]
    obtain ⟨U, hpm, hU, hUw⟩ := Classical.choose_spec (hsign_val z hz)
    exact ⟨hpm, U, hU, hUw⟩
  have hsign_loc : ∀ z ∈ V, ∃ U ∈ 𝓝 z, ∀ w ∈ U, signAt w = signAt z := by
    intro z hz
    obtain ⟨_, U, hU, hUw⟩ := hsign_spec z hz
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := mem_nhds_iff.mp (Filter.inter_mem (hV.mem_nhds hz) hU)
    refine ⟨W, hW_open.mem_nhds hzW, fun w hw => ?_⟩
    have hwV : w ∈ V := (hW_sub hw).1
    obtain ⟨_, U', hU', hU'u⟩ := hsign_spec w hwV
    obtain ⟨u, hu, hXu⟩ := hX_nonconst w (W ∩ U') (Filter.inter_mem (hW_open.mem_nhds hw) hU')
    have h1 : Y u - signAt z • X u = Y w - signAt z • X w := by
      have ha := hUw u (hW_sub hu.1).2
      have hb := hUw w (hW_sub hw).2
      exact ha.trans hb.symm
    have h2 : Y u - signAt w • X u = Y w - signAt w • X w := hU'u u hu.2
    have hdiff : (signAt w - signAt z) • (X u - X w) = 0 := by
      funext i
      have h1i := congrFun h1 i
      have h2i := congrFun h2 i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1i h2i ⊢
      have hid : (signAt w - signAt z) * (X u i - X w i) =
          (Y u i - signAt z * X u i) - (Y w i - signAt z * X w i) -
            ((Y u i - signAt w * X u i) - (Y w i - signAt w * X w i)) := by ring
      linarith
    have hXne : X u - X w ≠ 0 := sub_ne_zero.mpr hXu
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hXne)
  obtain ⟨ε₀, hε₀_eq⟩ := const_on_connected_of_locally_const hV hconn hsign_loc
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  have hε₀_pm : ε₀ = 1 ∨ ε₀ = -1 := by
    rw [← hε₀_eq z₀ hz₀]; exact (hsign_spec z₀ hz₀).1
  -- Step 2: Now `z ↦ Y z - ε₀ • X z` is locally constant on `V`, hence constant `= c₀`!
  have hshift_loc : ∀ z ∈ V, ∃ U ∈ 𝓝 z, ∀ w ∈ U, Y w - ε₀ • X w = Y z - ε₀ • X z := by
    intro z hz
    obtain ⟨_, U, hU, hUw⟩ := hsign_spec z hz
    rw [hε₀_eq z hz] at hUw
    exact ⟨U, hU, hUw⟩
  obtain ⟨c₀, hc₀⟩ := const_on_connected_of_locally_const hV hconn hshift_loc
  let B : MatQ 1 := Matrix.of fun _ _ => ε₀
  have hB_orth : Bᵀ * B = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq]
    rcases hε₀_pm with rfl | rfl <;> norm_num
  refine ⟨B, c₀, hB_orth, fun z hz => ?_⟩
  have h1 := hc₀ z hz
  funext i
  rw [Fin.eq_zero i]
  have h10 := congrFun h1 0
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h10
  change Y z 0 = (∑ j : Fin 1, B 0 j * X z j) + c₀ 0
  simp only [B, Matrix.of_apply, Fin.sum_univ_one]
  linarith

/-- Every smooth immersion `X : M → ℝ¹` on a connected smooth 1-manifold satisfies `Unique 1 X`. -/
theorem unique_one_one {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (R 1) M]
    {X : M → R 1} (hX : Immersion 1 X) : Unique 1 X :=
  one (global_one_one hX)

/-- Every smooth immersion `X : M → ℝ¹` on a connected smooth 1-manifold satisfies `Anchored 1 X`. -/
theorem anchored_one_one {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (R 1) M]
    {X : M → R 1} (hX : Immersion 1 X) : Anchored 1 X := by
  intro Y hY p heq
  obtain ⟨B, c, hB, hYc⟩ := global_one_one hX univ isOpen_univ isConnected_univ Y hY
  have hB_sq : (B 0 0) ^ 2 = 1 := by
    have h00 := congrFun (congrFun hB 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
    linarith [sq (B 0 0)]
  -- `X` is nonconstant on every neighborhood of `p`, so `B *ᵥ X + c =ᶠ[𝓝 p] X` forces `B 0 0 = 1` and `c = 0`!
  have hX_nc : ∃ w : M, Y w = X w ∧ X w ≠ X p := by
    let ch : Chart 1 M := ⟨chartAt (R 1) p, chart_mem_atlas (R 1) p⟩
    have hps : p ∈ ch.val.source := mem_chart_source (R 1) p
    let x₀ : R 1 := ch.val p
    have hx₀ : x₀ ∈ ch.val.target := ch.val.map_source hps
    have hU' : ch.val.symm ⁻¹' {w | Y w = X w} ∈ 𝓝 x₀ :=
      (ch.val.continuousOn_symm.continuousAt (ch.val.open_target.mem_nhds hx₀))
        (by rw [show ch.val.symm x₀ = p from ch.val.left_inv hps]; exact heq)
    by_contra hall
    push Not at hall
    have hev : localMap X ch =ᶠ[𝓝 x₀] fun _ => X p := by
      filter_upwards [hU'] with y hy
      exact hall (ch.val.symm y) hy
    have hfd : fderiv ℝ (localMap X ch) x₀ = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have hne := r1_injective_ne_zero (hX.2 ch x₀ hx₀)
    simp [hfd] at hne
  obtain ⟨w, hYw, hXw⟩ := hX_nc
  have hp0 : B 0 0 * X p 0 + c 0 = X p 0 := by
    have h1 := congrFun (hYc p trivial) 0
    have h2 := congrFun heq.self_of_nhds 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply] at h1
    linarith
  have hw0 : B 0 0 * X w 0 + c 0 = X w 0 := by
    have h1 := congrFun (hYc w trivial) 0
    have h2 := congrFun hYw 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply] at h1
    linarith
  have hXne0 : X w 0 - X p 0 ≠ 0 := fun h => hXw (funext fun i => by rw [Fin.eq_zero i]; linarith)
  have hB1 : B 0 0 = 1 := by
    have hmul : (B 0 0 - 1) * (X w 0 - X p 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hXne0)
  have hc0 : c 0 = 0 := by rw [hB1, one_mul] at hp0; linarith
  funext z i
  rw [Fin.eq_zero i]
  have h1 := congrFun (hYc z trivial) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply] at h1
  rw [hB1, hc0] at h1
  linarith

/-- Every smooth immersion `X : M → ℝ¹` on a connected smooth 1-manifold satisfies `Vanishes 1 X`. -/
theorem vanishes_one_one {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (R 1) M]
    {X : M → R 1} (hX : Immersion 1 X) : Vanishes 1 X := by
  intro c p D hd ho k
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro w ⟨V, hv, hz, rfl⟩
  obtain ⟨A, b, hA, he⟩ := (kernelRigid_one_one hX univ isOpen_univ isConnected_univ _).mp (bends_iff.mp hv)
  have hA0 : A = 0 := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have h := congrFun (congrFun hA 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Matrix.zero_apply]; linarith
  obtain ⟨y, hy⟩ := ho
  have hb0 : b = 0 := by
    have h1 := he y trivial
    have h2 := hz (std 1) y hy trivial
    simp only [hA0, Matrix.zero_mulVec, zero_add] at h1
    exact h1.symm.trans h2
  have h0 : V (std 1) = 0 := funext fun z => by simp [he z trivial, hA0, hb0]
  have hd' : IsOpen (Curved.domain X c (std 1)) := by
    have e : Curved.domain X c (std 1) = c.val.target :=
      Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    rw [e]; exact c.val.open_target
  have hY : OnPatch (Curved.domain X c (std 1)) (V (std 1) ∘ c.val.symm) := by
    rw [h0]; exact fun _ => contDiffAt_const
  have he' := (read_hol hd' p hY).zero (fun x r => by rw [read_val hd' p hY, h0]; rfl) p
  change cut k (readField p (V (std 1) ∘ c.val.symm) p) = 0
  rw [he', map_zero]

/-- At the critical dimension `(n, q) = (1, 1)`, ALL FIVE rigidity predicates hold `Typically 1`
(in fact on the ENTIRE set of immersions!) and ALL THREE flexibility predicates fail `Typically 1`
on any connected nontrivial smooth 1-manifold admitting an immersion. -/
theorem critical_one_one_typically {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [Nontrivial M]
    [ChartedSpace (R 1) M] [IsManifold 𝓘(ℝ, R 1) ∞ M]
    (hi : ∃ X : M → R 1, Immersion 1 X) :
    Typically 1 (KernelRigid (M := M) (q := 1) 1) ∧
    Typically 1 (Global (M := M) (q := 1) 1) ∧
    Typically 1 (Unique (M := M) (q := 1) 1) ∧
    Typically 1 (Anchored (M := M) (q := 1) 1) ∧
    Typically 1 (Vanishes (M := M) (q := 1) 1) ∧
    ¬ Typically 1 (Extends (M := M) (q := 1) 1) ∧
    ¬ Typically 1 (Abundant (M := M) (q := 1) 1) ∧
    ¬ Typically 1 (Many (M := M) (q := 1) 1 univ) := by
  let U : Set (M → R 1) := {X | Immersion 1 X}
  have hU_rel : RelativeGeneric 1 U :=
    ⟨fun _ h => h, fun X _ => by
      obtain ⟨C⟩ := Cover.exists_cover 1 M
      exact ⟨C.window 0 (fun _ => 1) (fun _ => one_pos), fun _ hY _ => hY⟩,
      fun X hX w => ⟨X, hX, fun i p _ => by simp [w.pos i]⟩⟩
  have hKR : Typically 1 (KernelRigid (M := M) (q := 1) 1) := ⟨U, hU_rel, fun _ h => kernelRigid_one_one h⟩
  have hGl : Typically 1 (Global (M := M) (q := 1) 1) := ⟨U, hU_rel, fun _ h => global_one_one h⟩
  have hUn : Typically 1 (Unique (M := M) (q := 1) 1) := ⟨U, hU_rel, fun _ h => unique_one_one h⟩
  have hAn : Typically 1 (Anchored (M := M) (q := 1) 1) := ⟨U, hU_rel, fun _ h => anchored_one_one h⟩
  have hVa : Typically 1 (Vanishes (M := M) (q := 1) 1) := ⟨U, hU_rel, fun _ h => vanishes_one_one h⟩
  refine ⟨hKR, hGl, hUn, hAn, hVa, ?_, ?_, ?_⟩
  · intro hExt
    exact clash hKR hExt hi fun _ h1 h2 => Bendings.incompatible zero_lt_one h1 h2
  · intro hAb
    exact clash hVa hAb hi fun _ h1 h2 => opposite h1 h2
  · intro hMa
    exact clash hUn hMa hi fun _ h1 h2 => clash_many h1 h2

/-- Helper: every chart on `R 1` is `std 1`. -/
private lemma r1_chart_eq (c : Chart 1 (R 1)) : c = std 1 :=
  Subtype.ext (Set.mem_singleton_iff.mp c.property)

/-- On `M = ℝ¹`, NO nonempty set `U ⊆ {X | Immersion 1 X}` admits a finite-order local right
inverse `Infinitesimal 1 U`: integrating a compactly supported positive bump `h` gives a nonzero
integral, contradicting `Y = 0` outside `supp h`. -/
theorem not_infinitesimal_one_one_real {U : Set (R 1 → R 1)}
    (hne : U.Nonempty) (himm : ∀ X ∈ U, Immersion 1 X) :
    ¬ Infinitesimal 1 U := by
  intro hinf
  obtain ⟨X, hXU⟩ := hne
  have hX_imm : Immersion 1 X := himm X hXU
  have hX_cd : ContDiff ℝ ∞ X := by simpa [localMap, std, contDiffOn_univ] using hX_imm.1 (std 1)
  obtain ⟨a, b, Ω, r, _, _, hsolve⟩ := hinf
  -- Construct a smooth symmetric 2-tensor `h` on `R 1` with `h(t) = β(t)` supported in `[-1, 1]`.
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let h : Tensors 1 (R 1) := fun _ x _ _ => β (x 0)
  have hh_sm : SmoothTensor h := by
    refine ⟨fun c => ?_, fun _ _ _ _ _ => rfl, fun c d x _ _ i j => ?_⟩
    · rw [r1_chart_eq c]
      refine contDiffOn_pi.mpr fun _ => contDiffOn_pi.mpr fun _ => ?_
      exact (β.contDiff.comp (contDiff_apply ℝ _ 0)).contDiffOn
    · rw [r1_chart_eq c, r1_chart_eq d]
      have hJ : J (std 1) (std 1) x 0 0 = 1 := by
        change fderiv ℝ (id : R 1 → R 1) x (basisVector 0) 0 = 1
        simp [basisVector]
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Fin.sum_univ_one, hJ, one_mul]
      rfl
  obtain ⟨Y, hY_sm, hlin, hform⟩ := hsolve X hXU h hh_sm
  have hY_cd : ContDiff ℝ ∞ Y := by simpa [localMap, std, contDiffOn_univ] using hY_sm (std 1)
  -- For `|t| ≥ 1`, `h = 0` on a neighborhood of `![t]`, so `jet b (h (std 1)) ![t] = 0`, hence `Y ![t] = 0`!
  have hY_zero_at (t : ℝ) (ht : 1 < |t|) : Y ![t] 0 = 0 := by
    have hev : h (std 1) =ᶠ[𝓝 (![t] : R 1)] 0 := by
      have hopen : IsOpen {x : R 1 | 1 < |x 0|} := isOpen_lt continuous_const (continuous_apply 0).abs
      filter_upwards [hopen.mem_nhds (by simpa using ht)] with x hx
      funext i j
      have hz : β (x 0) = 0 := β.zero_of_le_dist (by simpa [β, Real.dist_eq] using le_of_lt hx)
      exact hz
    have hjb : jet b (h (std 1)) ![t] = 0 := Nash.jet_zero hev
    have hval := hform (std 1) ![t] trivial
    change Y ![t] = r (std 1) (![t], jet a X ![t]) (jet b (h (std 1)) ![t]) at hval
    rw [hjb, map_zero] at hval
    exact congrFun hval 0
  -- Define 1D scalar functions `fX t = X ![t] 0`, `fY t = Y ![t] 0`.
  let fX : ℝ → ℝ := fun t => X ![t] 0
  let fY : ℝ → ℝ := fun t => Y ![t] 0
  have hfX_cd : ContDiff ℝ ∞ fX := (contDiff_apply ℝ _ 0).comp (hX_cd.comp contDiff_vec1)
  have hfY_cd : ContDiff ℝ ∞ fY := (contDiff_apply ℝ _ 0).comp (hY_cd.comp contDiff_vec1)
  have hderiv_eq (F : R 1 → R 1) (hF : ContDiff ℝ ∞ F) (t : ℝ) :
      deriv (fun s => F ![s] 0) t = fderiv ℝ F ![t] (basisVector 0) 0 := by
    let emb : ℝ →L[ℝ] R 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hemb : ∀ s, emb s = ![s] := fun s => funext fun i => by rw [Fin.eq_zero i]; rfl
    have hemb1 : emb 1 = basisVector 0 := funext fun i => by rw [Fin.eq_zero i]; simp [emb, basisVector]
    have h2 : HasFDerivAt (F ∘ emb) ((fderiv ℝ F ![t]).comp emb) t :=
      (show HasFDerivAt F (fderiv ℝ F ![t]) (emb t) by
        rw [hemb t]; exact (hF.differentiable (by simp) ![t]).hasFDerivAt).comp t emb.hasFDerivAt
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt).comp t h2
    have hcomp : HasFDerivAt (fun s => F ![s] 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
          ((fderiv ℝ F ![t]).comp emb)) t := by
      convert h1 using 1; funext s; simp [hemb]
    rw [hcomp.hasDerivAt.deriv]; simp [hemb1]
  -- `2 * deriv fX t * deriv fY t = β t` for all `t`, and `deriv fX t ≠ 0` has constant sign!
  have hprod_eq (t : ℝ) : 2 * deriv fX t * deriv fY t = β t := by
    have h00 := congrFun (congrFun (hlin (std 1) (mem_univ (![t] : R 1))) 0) 0
    change ∑ k : Fin 1, (fderiv ℝ X ![t] (basisVector 0) k * fderiv ℝ Y ![t] (basisVector 0) k +
        fderiv ℝ X ![t] (basisVector 0) k * fderiv ℝ Y ![t] (basisVector 0) k) = β t at h00
    simp only [Fin.sum_univ_one] at h00
    rw [hderiv_eq X hX_cd t, hderiv_eq Y hY_cd t]
    linarith
  have hfX_ne (t : ℝ) : deriv fX t ≠ 0 := by
    rw [hderiv_eq X hX_cd t]
    exact r1_injective_ne_zero (hX_imm.2 (std 1) ![t] trivial)
  have hfX_cont : Continuous (deriv fX) :=
    (hfX_cd.continuous_deriv (by simp))
  -- Since `deriv fX` is continuous and nowhere zero on connected `ℝ`, `deriv fX t` has constant sign!
  have hsame_sign (t : ℝ) : 0 < deriv fX 0 * deriv fX t := by
    by_contra hle
    push Not at hle
    have hneg : deriv fX 0 * deriv fX t < 0 := lt_of_le_of_ne hle (mul_ne_zero (hfX_ne 0) (hfX_ne t))
    have hcont_m : Continuous (fun s => deriv fX 0 * deriv fX s) := continuous_const.mul hfX_cont
    have h0pos : 0 < deriv fX 0 * deriv fX 0 := mul_self_pos.mpr (hfX_ne 0)
    have hzero : ∃ s, deriv fX 0 * deriv fX s = 0 := by
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h0t hcont_m.continuousOn ⟨hneg.le, h0pos.le⟩
        exact ⟨s, hs⟩
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hcont_m.continuousOn ⟨hneg.le, h0pos.le⟩
        exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hzero
    exact (mul_ne_zero (hfX_ne 0) (hfX_ne s)) hs
  -- Integrate `deriv fX 0 * deriv fY t = (deriv fX 0 / (2 * deriv fX t)) * β t` over `[-2, 2]`!
  have hint_zero : ∫ t in (-2 : ℝ)..2, deriv fX 0 * deriv fY t = 0 := by
    have hhas : ∀ t ∈ uIcc (-2 : ℝ) 2, HasDerivAt (fun s => deriv fX 0 * fY s) (deriv fX 0 * deriv fY t) t :=
      fun t _ => ((hfY_cd.differentiable (by simp) t).hasDerivAt).const_mul (deriv fX 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
      ((continuous_const.mul (hfY_cd.continuous_deriv (by simp))).intervalIntegrable (-2) 2)]
    have h2 : fY 2 = 0 := hY_zero_at 2 (by norm_num)
    have hm2 : fY (-2) = 0 := hY_zero_at (-2) (by norm_num)
    simp [h2, hm2]
  have hint_pos : 0 < ∫ t in (-2 : ℝ)..2, deriv fX 0 * deriv fY t := by
    let g : ℝ → ℝ := fun t => deriv fX 0 * deriv fY t
    have hg_cont : Continuous g := continuous_const.mul (hfY_cd.continuous_deriv (by simp))
    have hg_nn (t : ℝ) : 0 ≤ g t := by
      have h1 : g t = (deriv fX 0 * deriv fX t) * β t / (2 * (deriv fX t) ^ 2) := by
        dsimp only [g]
        have hpe := hprod_eq t
        field_simp [hfX_ne t]
        rw [← hpe]; ring
      rw [h1]
      exact div_nonneg (mul_nonneg (hsame_sign t).le β.nonneg) (by positivity)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-2) (-(1 / 2)))
      (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2)) (1 / 2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-2) (1 / 2))
      (hg_cont.intervalIntegrable (μ := volume) (1 / 2) 2)
    have hnn1 : 0 ≤ ∫ t in (-2 : ℝ)..(-(1 / 2)), g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => hg_nn t
    have hnn3 : 0 ≤ ∫ t in (1 / 2 : ℝ)..2, g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => hg_nn t
    have hmid_pos : 0 < ∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t := by
      have hpos_on : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), 0 < g t := fun t ht => by
        have hβ1 : β t = 1 := β.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ht)
        have h1 : g t = (deriv fX 0 * deriv fX t) / (2 * (deriv fX t) ^ 2) := by
          have hpe := hprod_eq t; rw [hβ1] at hpe
          calc g t = deriv fX 0 * deriv fY t := rfl
            _ = deriv fX 0 * (2 * deriv fX t * deriv fY t) * deriv fX t / (2 * (deriv fX t) ^ 2) := by
                field_simp [hfX_ne t]
            _ = (deriv fX 0 * deriv fX t) / (2 * (deriv fX t) ^ 2) := by rw [hpe]; ring
        rw [h1]
        exact div_pos (hsame_sign t) (mul_pos two_pos (sq_pos_of_ne_zero (hfX_ne t)))
      obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).exists_isMinOn
        ⟨0, by norm_num, by norm_num⟩ hg_cont.continuousOn
      have hc : 0 < g t₀ := hpos_on t₀ ht₀
      have hle : ∫ _ in (-(1 / 2) : ℝ)..(1 / 2), g t₀ ≤ ∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _) fun t ht => hmin ht
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    linarith
  linarith

/-- Helper: uniform `C^m`-continuity of composition `g ↦ F ∘ g` on a compact interval `K ⊂ ℝ`
when `F` is smooth on `(0, ∞)` and `g₀ > 0` on `K`. -/
private lemma comp_iteratedDeriv_uniform_close {K : Set ℝ} (hK : IsCompact K) :
    ∀ (m : ℕ) (F : ℝ → ℝ), ContDiffOn ℝ ∞ F (Ioi 0) →
    ∀ (g₀ : ℝ → ℝ), ContDiff ℝ ∞ g₀ → (∀ t ∈ K, 0 < g₀ t) →
    ∀ ε > 0, ∃ δ > 0, ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
      (∀ t ∈ K, ∀ j ≤ m, |iteratedDeriv j g t - iteratedDeriv j g₀ t| < δ) →
      (∀ t ∈ K, 0 < g t) ∧
      ∀ t ∈ K, ∀ j ≤ m, |iteratedDeriv j (F ∘ g) t - iteratedDeriv j (F ∘ g₀) t| < ε := by
  intro m
  induction m with
  | zero =>
    intro F hF g₀ hg₀ hg₀_pos ε hε
    by_cases hKne : K.Nonempty
    · obtain ⟨t_min, ht_min, hmin⟩ := hK.exists_isMinOn hKne hg₀.continuous.continuousOn
      obtain ⟨t_max, ht_max, hmax⟩ := hK.exists_isMaxOn hKne hg₀.continuous.continuousOn
      let a : ℝ := g₀ t_min / 2
      let b : ℝ := g₀ t_max + g₀ t_min / 2
      have ha_pos : 0 < a := half_pos (hg₀_pos t_min ht_min)
      have hab : Icc a b ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le ha_pos hu.1
      have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous
        (hF.continuousOn.mono hab)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ₁, hδ₁, hbd⟩ := huc ε hε
      let δ : ℝ := min (g₀ t_min / 2) δ₁
      refine ⟨δ, lt_min (half_pos (hg₀_pos t_min ht_min)) hδ₁, fun g _ hclose => ?_⟩
      have hg_pos (t : ℝ) (ht : t ∈ K) : 0 < g t := by
        have h0 := hclose t ht 0 le_rfl
        simp only [iteratedDeriv_zero] at h0
        have h1 := (abs_lt.mp h0).1
        have h2 : δ ≤ g₀ t_min / 2 := min_le_left _ _
        have h3 : g₀ t_min ≤ g₀ t := hmin ht
        linarith [hg₀_pos t_min ht_min]
      refine ⟨hg_pos, fun t ht j hj => ?_⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simp only [iteratedDeriv_zero, Function.comp_apply]
      have h0 := hclose t ht 0 le_rfl
      simp only [iteratedDeriv_zero] at h0
      have hmin_le : g₀ t_min ≤ g₀ t := hmin ht
      have hmax_le : g₀ t ≤ g₀ t_max := hmax ht
      have hδ_le : δ ≤ g₀ t_min / 2 := min_le_left _ _
      have hgt_in : g t ∈ Icc a b := ⟨by dsimp only [a]; linarith [(abs_lt.mp h0).1],
        by dsimp only [b]; linarith [(abs_lt.mp h0).2]⟩
      have hg0_in : g₀ t ∈ Icc a b := ⟨by dsimp only [a]; linarith [hg₀_pos t_min ht_min],
        by dsimp only [b]; linarith [hg₀_pos t_min ht_min]⟩
      have hdist : dist (g t) (g₀ t) < δ₁ := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le h0 (min_le_right _ _)
      simpa [Real.dist_eq] using hbd (g t) hgt_in (g₀ t) hg0_in hdist
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, one_pos, fun _ _ _ => ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩⟩
  | succ m ih =>
    intro F hF g₀ hg₀ hg₀_pos ε hε
    -- Bounds on `iteratedDeriv i (deriv F ∘ g₀)` and `iteratedDeriv i (deriv g₀)` over compact `K`!
    have hF'_cd : ContDiffOn ℝ ∞ (deriv F) (Ioi 0) :=
      hF.deriv_of_isOpen isOpen_Ioi (by simp)
    have hF'g₀_cd : ContDiffOn ℝ ∞ (deriv F ∘ g₀) K :=
      hF'_cd.comp hg₀.contDiffOn (fun t ht => hg₀_pos t ht)
    have hB_ex : ∃ B : ℝ, 1 ≤ B ∧
        ∀ t ∈ K, ∀ j ≤ m,
          |iteratedDeriv j (deriv F ∘ g₀) t| ≤ B ∧ |iteratedDeriv (j + 1) g₀ t| ≤ B := by
      have h1 (j : Fin (m + 1)) : ∃ Bj : ℝ, 0 ≤ Bj ∧
          ∀ t ∈ K, |iteratedDeriv j.val (deriv F ∘ g₀) t| ≤ Bj ∧ |iteratedDeriv (j.val + 1) g₀ t| ≤ Bj := by
        have hcont1 : ContinuousOn (fun t => |iteratedDeriv j.val (deriv F ∘ g₀) t|) K := by
          have hopen : IsOpen (g₀ ⁻¹' Ioi 0) := isOpen_Ioi.preimage hg₀.continuous
          have hsub : K ⊆ g₀ ⁻¹' Ioi 0 := fun t ht => hg₀_pos t ht
          have hcd_open : ContDiffOn ℝ ∞ (deriv F ∘ g₀) (g₀ ⁻¹' Ioi 0) :=
            hF'_cd.comp hg₀.contDiffOn (fun _ ht => ht)
          have hcd_at : ∀ t ∈ g₀ ⁻¹' Ioi 0, ContDiffAt ℝ ∞ (deriv F ∘ g₀) t :=
            fun t ht => hcd_open.contDiffAt (hopen.mem_nhds ht)
          have hcont_at : ∀ t ∈ K, ContinuousAt (iteratedDeriv j.val (deriv F ∘ g₀)) t := fun t ht => by
            have := ((hcd_at t (hsub ht)).iteratedFDeriv_right (i := j.val) (m := (0 : ℕ∞)) (by simp)).continuousAt
            have heq : iteratedDeriv j.val (deriv F ∘ g₀) =
                fun s => iteratedFDeriv ℝ j.val (deriv F ∘ g₀) s (fun _ => 1) :=
              funext fun s => iteratedDeriv_eq_iteratedFDeriv
            rw [heq]
            exact (continuous_eval_const (fun _ : Fin j.val => (1 : ℝ))).continuousAt.comp this
          exact (fun t ht => (hcont_at t ht).abs.continuousWithinAt)
        have hcont2 : ContinuousOn (fun t => |iteratedDeriv (j.val + 1) g₀ t|) K :=
          (hg₀.continuous_iteratedDeriv (j.val + 1) (by simp)).abs.continuousOn
        by_cases hKne : K.Nonempty
        · obtain ⟨t₁, _, ht₁⟩ := hK.exists_isMaxOn hKne hcont1
          obtain ⟨t₂, _, ht₂⟩ := hK.exists_isMaxOn hKne hcont2
          refine ⟨max |iteratedDeriv j.val (deriv F ∘ g₀) t₁| |iteratedDeriv (j.val + 1) g₀ t₂|,
            le_trans (abs_nonneg _) (le_max_left _ _), fun t ht =>
              ⟨(ht₁ ht).trans (le_max_left _ _), (ht₂ ht).trans (le_max_right _ _)⟩⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
          exact ⟨0, le_rfl, fun _ h => False.elim h⟩
      choose Bj hBj_nn hBj using h1
      let B : ℝ := 1 + ∑ j : Fin (m + 1), Bj j
      have hB1 : 1 ≤ B := by
        have hnn : 0 ≤ ∑ j : Fin (m + 1), Bj j := Finset.sum_nonneg fun j _ => hBj_nn j
        dsimp only [B]; linarith
      refine ⟨B, hB1, fun t ht j hj => ?_⟩
      have hle : Bj ⟨j, Nat.lt_succ_of_le hj⟩ ≤ B := by
        have hs : Bj ⟨j, Nat.lt_succ_of_le hj⟩ ≤ ∑ i : Fin (m + 1), Bj i :=
          Finset.single_le_sum (fun i _ => hBj_nn i) (Finset.mem_univ _)
        dsimp only [B]; linarith
      exact ⟨(hBj ⟨j, Nat.lt_succ_of_le hj⟩ t ht).1.trans hle,
             (hBj ⟨j, Nat.lt_succ_of_le hj⟩ t ht).2.trans hle⟩
    obtain ⟨B, hB1, hB⟩ := hB_ex
    let η : ℝ := min 1 (ε / ((2 : ℝ) ^ m * (2 * B + 1)))
    have hη_pos : 0 < η := lt_min one_pos (div_pos hε (by positivity))
    obtain ⟨δ₁, hδ₁, hih1⟩ := ih F hF g₀ hg₀ hg₀_pos ε hε
    obtain ⟨δ₂, hδ₂, hih2⟩ := ih (deriv F) hF'_cd g₀ hg₀ hg₀_pos η hη_pos
    let δ : ℝ := min (min δ₁ δ₂) η
    refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) hη_pos, fun g hg hclose => ?_⟩
    have hcl1 : ∀ t ∈ K, ∀ j ≤ m, |iteratedDeriv j g t - iteratedDeriv j g₀ t| < δ₁ :=
      fun t ht j hj => (hclose t ht j (by omega)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hcl2 : ∀ t ∈ K, ∀ j ≤ m, |iteratedDeriv j g t - iteratedDeriv j g₀ t| < δ₂ :=
      fun t ht j hj => (hclose t ht j (by omega)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨hg_pos, hres1⟩ := hih1 g hg hcl1
    obtain ⟨_, hres2⟩ := hih2 g hg hcl2
    refine ⟨hg_pos, fun t ht j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · -- `j = m + 1`: `iteratedDeriv (m + 1) (F ∘ g) = iteratedDeriv m ((deriv F ∘ g) * deriv g)`!
      have hev_eq (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hu_pos : 0 < u t) :
          iteratedDeriv (m + 1) (F ∘ u) t =
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            iteratedDeriv i (deriv F ∘ u) t * iteratedDeriv (m - i + 1) u t := by
        have hopen : IsOpen (u ⁻¹' Ioi 0) := isOpen_Ioi.preimage hu.continuous
        have hev_d : deriv (F ∘ u) =ᶠ[𝓝 t] (deriv F ∘ u) * deriv u := by
          filter_upwards [hopen.mem_nhds hu_pos] with s hs
          have hF_d : DifferentiableAt ℝ F (u s) := (hF.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by simp)
          exact deriv_comp s hF_d (hu.differentiable (by simp) s)
        have hcd1 : ContDiffAt ℝ m (deriv F ∘ u) t :=
          ((hF'_cd.contDiffAt (isOpen_Ioi.mem_nhds hu_pos)).comp t hu.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
        have hcd2 : ContDiffAt ℝ m (deriv u) t :=
          ((contDiff_infty_iff_deriv.mp hu).2).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        rw [iteratedDeriv_succ', hev_d.iteratedDeriv_eq, iteratedDeriv_mul hcd1 hcd2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← iteratedDeriv_succ' (n := m - i)]
      rw [hev_eq g hg (hg_pos t ht), hev_eq g₀ hg₀ (hg₀_pos t ht), ← Finset.sum_sub_distrib]
      have hterm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
          |(m.choose i : ℝ) * iteratedDeriv i (deriv F ∘ g) t * iteratedDeriv (m - i + 1) g t -
           (m.choose i : ℝ) * iteratedDeriv i (deriv F ∘ g₀) t * iteratedDeriv (m - i + 1) g₀ t| <
          (m.choose i : ℝ) * ((2 * B + 1) * η) := by
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hmi : m - i ≤ m := Nat.sub_le m i
        have hA : |iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t| < η :=
          hres2 t ht i him
        have hC : |iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t| < η :=
          (hclose t ht (m - i + 1) (by omega)).trans_le (min_le_right _ _)
        have hB1' := (hB t ht i him).1
        have hB2' := (hB t ht (m - i) hmi).2
        have hcho_pos : (0 : ℝ) < (m.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos him)
        have hsplit : (m.choose i : ℝ) * iteratedDeriv i (deriv F ∘ g) t * iteratedDeriv (m - i + 1) g t -
            (m.choose i : ℝ) * iteratedDeriv i (deriv F ∘ g₀) t * iteratedDeriv (m - i + 1) g₀ t =
            (m.choose i : ℝ) *
              ((iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t) *
                (iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t) +
               (iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t) *
                iteratedDeriv (m - i + 1) g₀ t +
               iteratedDeriv i (deriv F ∘ g₀) t *
                (iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t)) := by ring
        rw [hsplit, abs_mul, abs_of_pos hcho_pos]
        refine mul_lt_mul_of_pos_left ?_ hcho_pos
        have htri : |(iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t) *
              (iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t) +
             (iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t) *
              iteratedDeriv (m - i + 1) g₀ t +
             iteratedDeriv i (deriv F ∘ g₀) t *
              (iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t)| ≤
            |iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t| *
              |iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t| +
            |iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t| *
              |iteratedDeriv (m - i + 1) g₀ t| +
            |iteratedDeriv i (deriv F ∘ g₀) t| *
              |iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))) (by rw [abs_mul]))
        have hη1 : η ≤ 1 := min_le_left _ _
        have h1 : |iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t| *
            |iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t| < 1 * η := by
          nlinarith [abs_nonneg (iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t),
            abs_nonneg (iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t)]
        have h2 : |iteratedDeriv i (deriv F ∘ g) t - iteratedDeriv i (deriv F ∘ g₀) t| *
            |iteratedDeriv (m - i + 1) g₀ t| ≤ η * B :=
          mul_le_mul hA.le hB2' (abs_nonneg _) hη_pos.le
        have h3 : |iteratedDeriv i (deriv F ∘ g₀) t| *
            |iteratedDeriv (m - i + 1) g t - iteratedDeriv (m - i + 1) g₀ t| ≤ B * η :=
          mul_le_mul hB1' hC.le (abs_nonneg _) (by linarith)
        linarith
      have hsum_lt : |∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * iteratedDeriv i (deriv F ∘ g) t * iteratedDeriv (m - i + 1) g t -
           (m.choose i : ℝ) * iteratedDeriv i (deriv F ∘ g₀) t * iteratedDeriv (m - i + 1) g₀ t)| <
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((2 * B + 1) * η) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
        exact Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ hterm
      have hsum_eq : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((2 * B + 1) * η) =
          (2 : ℝ) ^ m * (2 * B + 1) * η := by
        rw [← Finset.sum_mul]
        have hbin : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [hbin]; ring
      have hη_le : (2 : ℝ) ^ m * (2 * B + 1) * η ≤ ε := by
        have h := min_le_right (1 : ℝ) (ε / ((2 : ℝ) ^ m * (2 * B + 1)))
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m * (2 * B + 1) := by positivity
        have := mul_le_mul_of_nonneg_left h hpos.le
        rwa [mul_div_cancel₀ ε hpos.ne'] at this
      linarith
    · exact hres1 t ht j (Nat.lt_succ_iff.mp hlt)

/-- No compact nonempty smooth 1-manifold immerses into `ℝ¹`: any smooth `X : M → ℝ¹` attains a
global maximum in coordinate `0`, where `dX = 0`. -/
theorem not_exists_immersion_compact_one {M : Type} [Nonempty M] [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (R 1) M] :
    ¬ ∃ X : M → R 1, Immersion 1 X := by
  rintro ⟨X, hX⟩
  have hX_cont : Continuous (fun p : M => X p 0) := by
    rw [continuous_iff_continuousAt]
    intro p
    let c : Chart 1 M := ⟨chartAt (R 1) p, chart_mem_atlas (R 1) p⟩
    have hps : p ∈ c.val.source := mem_chart_source (R 1) p
    have hcd := (hX.1 c).contDiffAt (c.val.open_target.mem_nhds (c.val.map_source hps))
    have hcomp : ContinuousAt (fun q => localMap X c (c.val q) 0) p :=
      ((continuous_apply 0).continuousAt.comp hcd.continuousAt).comp
        (c.val.continuousOn.continuousAt (c.val.open_source.mem_nhds hps))
    refine hcomp.congr ?_
    filter_upwards [c.val.open_source.mem_nhds hps] with q hq
    simp [localMap, c.val.left_inv hq]
  obtain ⟨p, _, hp_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hX_cont.continuousOn
  let c : Chart 1 M := ⟨chartAt (R 1) p, chart_mem_atlas (R 1) p⟩
  have hps : p ∈ c.val.source := mem_chart_source (R 1) p
  let x₀ : R 1 := c.val p
  have hx₀ : x₀ ∈ c.val.target := c.val.map_source hps
  have hcd := (hX.1 c).contDiffAt (c.val.open_target.mem_nhds hx₀)
  let g : ℝ → ℝ := fun t => localMap X c ![t] 0
  have hg_max : IsLocalMax g (x₀ 0) := by
    have hnhds : (fun t : ℝ => (![t] : R 1)) ⁻¹' c.val.target ∈ 𝓝 (x₀ 0) := by
      have hpt : (![x₀ 0] : R 1) = x₀ := funext fun i => by rw [Fin.eq_zero i]; rfl
      exact (c.val.open_target.preimage contDiff_vec1.continuous).mem_nhds (by simpa [hpt] using hx₀)
    filter_upwards [hnhds] with t ht
    have hpt : (![x₀ 0] : R 1) = x₀ := funext fun i => by rw [Fin.eq_zero i]; rfl
    change X (c.val.symm ![t]) 0 ≤ X (c.val.symm ![x₀ 0]) 0
    rw [hpt, c.val.left_inv hps]
    exact hp_max trivial
  have hderiv0 : deriv g (x₀ 0) = 0 := hg_max.deriv_eq_zero
  have hderiv_eq : deriv g (x₀ 0) = fderiv ℝ (localMap X c) x₀ (basisVector 0) 0 := by
    let emb : ℝ →L[ℝ] R 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hemb : ∀ s, emb s = ![s] := fun s => funext fun i => by rw [Fin.eq_zero i]; rfl
    have hemb1 : emb 1 = basisVector 0 := funext fun i => by rw [Fin.eq_zero i]; simp [emb, basisVector]
    have hpt : emb (x₀ 0) = x₀ := funext fun i => by rw [Fin.eq_zero i]; simp [emb]
    have h2 : HasFDerivAt (localMap X c ∘ emb) ((fderiv ℝ (localMap X c) x₀).comp emb) (x₀ 0) :=
      (show HasFDerivAt (localMap X c) (fderiv ℝ (localMap X c) x₀) (emb (x₀ 0)) by
        rw [hpt]; exact (hcd.differentiableAt (by simp)).hasFDerivAt).comp (x₀ 0) emb.hasFDerivAt
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt).comp (x₀ 0) h2
    have hcomp : HasFDerivAt g ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
        ((fderiv ℝ (localMap X c) x₀).comp emb)) (x₀ 0) := by
      convert h1 using 1; funext s; simp [g, hemb]
    rw [hcomp.hasDerivAt.deriv]; simp [hemb1]
  exact r1_injective_ne_zero (hX.2 c x₀ hx₀) (hderiv_eq.symm.trans hderiv0)

/-- Helper: relate `‖iteratedFDeriv ℝ j F ![t]‖` and `|iteratedDeriv j (fun s => F ![s] 0) t|` on `R 1 → R 1`. -/
private lemma norm_iteratedFDeriv_r1_eq (F : R 1 → R 1) (hF : ContDiff ℝ ∞ F) (j : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ j F ![t]‖ = |iteratedDeriv j (fun s => F ![s] 0) t| := by
  let eR : ℝ ≃L[ℝ] R 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have heR_eq (s : ℝ) : (eR : ℝ →L[ℝ] R 1) s = ![s] := funext fun i => by rw [Fin.eq_zero i]; rfl
  have heR_norm : ‖(eR : ℝ →L[ℝ] R 1)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg s)]
    intro i; rw [Fin.eq_zero i]; rfl
  have heR_inv_norm : ‖(eR.symm : R 1 →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]; exact norm_le_pi_norm x 0
  have hcomp_eq : (fun s => F ![s] 0) = (eR.symm : R 1 →L[ℝ] ℝ) ∘ F ∘ (eR : ℝ →L[ℝ] R 1) := by
    funext s; change F ![s] 0 = F ((eR : ℝ →L[ℝ] R 1) s) 0; rw [heR_eq s]
  have heq_it : iteratedFDeriv ℝ j (fun s => F ![s] 0) t =
      (eR.symm : R 1 →L[ℝ] ℝ).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ j F ![t]).compContinuousLinearMap fun _ => (eR : ℝ →L[ℝ] R 1)) := by
    rw [hcomp_eq]
    have h1 := (eR.symm : R 1 →L[ℝ] ℝ).iteratedFDeriv_comp_left
      ((hF.comp (eR : ℝ →L[ℝ] R 1).contDiff).contDiffAt (x := t)) (i := j) (by simp)
    rw [h1]
    congr 1
    have h2 := (eR : ℝ →L[ℝ] R 1).iteratedFDeriv_comp_right hF t (i := j) (by simp)
    simpa [heR_eq t] using h2
  have hle1 : |iteratedDeriv j (fun s => F ![s] 0) t| ≤ ‖iteratedFDeriv ℝ j F ![t]‖ := by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, heq_it]
    calc ‖(eR.symm : R 1 →L[ℝ] ℝ).compContinuousMultilinearMap
            ((iteratedFDeriv ℝ j F ![t]).compContinuousLinearMap fun _ => (eR : ℝ →L[ℝ] R 1))‖
        ≤ ‖(eR.symm : R 1 →L[ℝ] ℝ)‖ *
            ‖(iteratedFDeriv ℝ j F ![t]).compContinuousLinearMap fun _ => (eR : ℝ →L[ℝ] R 1)‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * (‖iteratedFDeriv ℝ j F ![t]‖ * ∏ _ : Fin j, ‖(eR : ℝ →L[ℝ] R 1)‖) := by
          refine mul_le_mul heR_inv_norm
            (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖iteratedFDeriv ℝ j F ![t]‖ * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) zero_le_one
          calc ∏ _ : Fin j, ‖(eR : ℝ →L[ℝ] R 1)‖ = ‖(eR : ℝ →L[ℝ] R 1)‖ ^ j := by simp [Finset.prod_const]
            _ ≤ 1 := pow_le_one₀ (norm_nonneg _) heR_norm
      _ = ‖iteratedFDeriv ℝ j F ![t]‖ := by ring
  have hle2 : ‖iteratedFDeriv ℝ j F ![t]‖ ≤ |iteratedDeriv j (fun s => F ![s] 0) t| := by
    have hF_eq : F = (eR : ℝ →L[ℝ] R 1) ∘ (fun s => F ![s] 0) ∘ (eR.symm : R 1 →L[ℝ] ℝ) := by
      funext x i; rw [Fin.eq_zero i]
      have hx : ![x 0] = x := funext fun a => by rw [Fin.eq_zero a]; rfl
      simp [eR, hx]
    have hcd_s : ContDiff ℝ ∞ (fun s => F ![s] 0) :=
      (contDiff_apply ℝ _ 0).comp (hF.comp contDiff_vec1)
    have h1 := (eR : ℝ →L[ℝ] R 1).iteratedFDeriv_comp_left
      ((hcd_s.comp (eR.symm : R 1 →L[ℝ] ℝ).contDiff).contDiffAt (x := ![t])) (i := j) (by simp)
    have h2 := (eR.symm : R 1 →L[ℝ] ℝ).iteratedFDeriv_comp_right hcd_s ![t] (i := j) (by simp)
    have heRst : (eR.symm : R 1 →L[ℝ] ℝ) ![t] = t := rfl
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    conv_lhs => rw [hF_eq]
    rw [h1, h2, heRst]
    calc ‖(eR : ℝ →L[ℝ] R 1).compContinuousMultilinearMap
            ((iteratedFDeriv ℝ j (fun s => F ![s] 0) t).compContinuousLinearMap fun _ =>
              (eR.symm : R 1 →L[ℝ] ℝ))‖
        ≤ ‖(eR : ℝ →L[ℝ] R 1)‖ *
            ‖(iteratedFDeriv ℝ j (fun s => F ![s] 0) t).compContinuousLinearMap fun _ =>
              (eR.symm : R 1 →L[ℝ] ℝ)‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * (‖iteratedFDeriv ℝ j (fun s => F ![s] 0) t‖ * ∏ _ : Fin j, ‖(eR.symm : R 1 →L[ℝ] ℝ)‖) := by
          refine mul_le_mul heR_norm
            (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖iteratedFDeriv ℝ j (fun s => F ![s] 0) t‖ * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) zero_le_one
          calc ∏ _ : Fin j, ‖(eR.symm : R 1 →L[ℝ] ℝ)‖ = ‖(eR.symm : R 1 →L[ℝ] ℝ)‖ ^ j := by simp [Finset.prod_const]
            _ ≤ 1 := pow_le_one₀ (norm_nonneg _) heR_inv_norm
      _ = ‖iteratedFDeriv ℝ j (fun s => F ![s] 0) t‖ := by ring
  exact le_antisymm hle2 hle1

/-- Helper: scalar `iteratedDeriv` bound from matrix `iteratedFDeriv` norm on `R 1 → Mat 1`. -/
private lemma abs_iteratedDeriv_le_norm_mat1 (G : R 1 → Mat 1) (hG : ContDiff ℝ ∞ G) (j : ℕ) (t : ℝ) :
    |iteratedDeriv j (fun s => G ![s] 0 0) t| ≤ ‖iteratedFDeriv ℝ j G ![t]‖ := by
  let eR : ℝ ≃L[ℝ] R 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have heR_eq (s : ℝ) : (eR : ℝ →L[ℝ] R 1) s = ![s] := funext fun i => by rw [Fin.eq_zero i]; rfl
  let p00 : Mat 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => R 1) (0 : Fin 1))
  have hp00_norm : ‖p00‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
    rw [one_mul]; exact (norm_le_pi_norm (M 0) 0).trans (norm_le_pi_norm M 0)
  have heR_norm : ‖(eR : ℝ →L[ℝ] R 1)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg s)]
    intro i; rw [Fin.eq_zero i]; rfl
  have hcomp_eq : (fun s => G ![s] 0 0) = p00 ∘ G ∘ (eR : ℝ →L[ℝ] R 1) := by
    funext s; change G ![s] 0 0 = G ((eR : ℝ →L[ℝ] R 1) s) 0 0; rw [heR_eq s]
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hcomp_eq]
  rw [p00.iteratedFDeriv_comp_left ((hG.comp (eR : ℝ →L[ℝ] R 1).contDiff).contDiffAt (x := t)) (i := j) (by simp),
    (eR : ℝ →L[ℝ] R 1).iteratedFDeriv_comp_right hG t (i := j) (by simp), heR_eq t]
  calc ‖p00.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ j G ![t]).compContinuousLinearMap fun _ => (eR : ℝ →L[ℝ] R 1))‖
      ≤ ‖p00‖ * ‖(iteratedFDeriv ℝ j G ![t]).compContinuousLinearMap fun _ => (eR : ℝ →L[ℝ] R 1)‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * (‖iteratedFDeriv ℝ j G ![t]‖ * ∏ _ : Fin j, ‖(eR : ℝ →L[ℝ] R 1)‖) := by
        refine mul_le_mul hp00_norm
          (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
          (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖iteratedFDeriv ℝ j G ![t]‖ * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) zero_le_one
        calc ∏ _ : Fin j, ‖(eR : ℝ →L[ℝ] R 1)‖ = ‖(eR : ℝ →L[ℝ] R 1)‖ ^ j := by simp [Finset.prod_const]
          _ ≤ 1 := pow_le_one₀ (norm_nonneg _) heR_norm
    _ = ‖iteratedFDeriv ℝ j G ![t]‖ := by ring

/-- Helper: `deriv (fun s => F ![s] 0) t = fderiv ℝ F ![t] (basisVector 0) 0` for smooth `F : R 1 → R 1`. -/
private lemma r1_deriv_eq_fderiv (F : R 1 → R 1) (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    deriv (fun s => F ![s] 0) t = fderiv ℝ F ![t] (basisVector 0) 0 := by
  let emb : ℝ →L[ℝ] R 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hemb : ∀ s, emb s = ![s] := fun s => funext fun i => by rw [Fin.eq_zero i]; rfl
  have hemb1 : emb 1 = basisVector 0 := funext fun i => by rw [Fin.eq_zero i]; simp [emb, basisVector]
  have h2 : HasFDerivAt (F ∘ emb) ((fderiv ℝ F ![t]).comp emb) t :=
    (show HasFDerivAt F (fderiv ℝ F ![t]) (emb t) by
      rw [hemb t]; exact (hF.differentiable (by simp) ![t]).hasFDerivAt).comp t emb.hasFDerivAt
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt).comp t h2
  have hcomp : HasFDerivAt (fun s => F ![s] 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
        ((fderiv ℝ F ![t]).comp emb)) t := by
    convert h1 using 1; funext s; simp [hemb]
  rw [hcomp.hasDerivAt.deriv]; simp [hemb1]

/-- Helper: for any smooth immersion `X : R 1 → R 1`, `deriv (fun t => X ![t] 0)` has constant sign `σ ∈ {1, -1}`. -/
private lemma r1_immersion_const_sign {X : R 1 → R 1} (hX : Immersion 1 X) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ t : ℝ, 0 < σ * deriv (fun s => X ![s] 0) t := by
  have hX_cd : ContDiff ℝ ∞ X := by simpa [localMap, std, contDiffOn_univ] using hX.1 (std 1)
  let fX : ℝ → ℝ := fun t => X ![t] 0
  have hfX_cd : ContDiff ℝ ∞ fX := (contDiff_apply ℝ _ 0).comp (hX_cd.comp contDiff_vec1)
  have hfX_ne (t : ℝ) : deriv fX t ≠ 0 := by
    rw [r1_deriv_eq_fderiv X hX_cd t]; exact r1_injective_ne_zero (hX.2 (std 1) ![t] trivial)
  let σ : ℝ := if 0 < deriv fX 0 then 1 else -1
  refine ⟨σ, by dsimp only [σ]; split_ifs <;> norm_num, fun t => ?_⟩
  have hprod_pos : 0 < deriv fX 0 * deriv fX t := by
    by_contra hle; push Not at hle
    have hneg : deriv fX 0 * deriv fX t < 0 := lt_of_le_of_ne hle (mul_ne_zero (hfX_ne 0) (hfX_ne t))
    have hcont_m : Continuous (fun s => deriv fX 0 * deriv fX s) :=
      continuous_const.mul (hfX_cd.continuous_deriv (by simp))
    have h0pos : 0 < deriv fX 0 * deriv fX 0 := mul_self_pos.mpr (hfX_ne 0)
    have hz : ∃ s, deriv fX 0 * deriv fX s = 0 := by
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h0t hcont_m.continuousOn ⟨hneg.le, h0pos.le⟩; exact ⟨s, hs⟩
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hcont_m.continuousOn ⟨hneg.le, h0pos.le⟩; exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hz; exact (mul_ne_zero (hfX_ne 0) (hfX_ne s)) hs
  dsimp only [σ]; split_ifs with h0
  · nlinarith
  · have h0lt : deriv fX 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hfX_ne 0)
    nlinarith

/-- **DISPROOF of strong Whitney `LocallyOpen 1 U` on `M = ℝ¹`**:
for EVERY nonempty set `U ⊆ {X : R 1 → R 1 | Immersion 1 X}`, `LocallyOpen 1 U` FAILS!
A strong Whitney `C¹`-window `v` whose tolerances decay as `1/(i + 1) → 0` at `±∞` forces
any metric realization `Y` of `metric X + c · φ` (with `φ ≥ 0, φ ≢ 0` supported in `(-1, 1)`)
to satisfy `Y = X` on both `[1, ∞)` and `(-∞, -1]`, contradicting the strictly larger length
`∫_{-1}^1 √(X'² + c φ) > ∫_{-1}^1 |X'|`. -/
theorem not_locallyOpen_one_one_real {U : Set (R 1 → R 1)}
    (hne : U.Nonempty) (himm : ∀ X ∈ U, Immersion 1 X) :
    ¬ LocallyOpen 1 U := by
  intro hopen
  obtain ⟨X, hXU⟩ := hne
  have hX : Immersion 1 X := himm X hXU
  have hX_cd : ContDiff ℝ ∞ X := by simpa [localMap, std, contDiffOn_univ] using hX.1 (std 1)
  let fX : ℝ → ℝ := fun t => X ![t] 0
  have hfX_cd : ContDiff ℝ ∞ fX := (contDiff_apply ℝ _ 0).comp (hX_cd.comp contDiff_vec1)
  obtain ⟨σ, hσ_sq, hσ_pos⟩ := r1_immersion_const_sign hX
  -- Tile `ℝ` by unit intervals `[a i, a i + 1]` covering all of `ℝ`.
  let a : ℕ → ℝ := fun i => if i % 2 = 0 then (i / 2 : ℕ) else -((i / 2 : ℕ) : ℝ) - 1
  let Ki : ℕ → Set (R 1) := fun i => {x : R 1 | x 0 ∈ Icc (a i) (a i + 1)}
  have hKi_compact (i : ℕ) : IsCompact (Ki i) := by
    let eR : ℝ ≃L[ℝ] R 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
    have heq : Ki i = eR '' Icc (a i) (a i + 1) := by
      ext x; constructor
      · intro hx; exact ⟨x 0, hx, funext fun j => by rw [Fin.eq_zero j]; rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [heq]; exact isCompact_Icc.image eR.continuous
  have hKi_lf : LocallyFinite Ki := by
    intro p
    refine ⟨{x : R 1 | |x 0 - p 0| < 1}, (isOpen_lt ((continuous_apply 0).sub continuous_const).abs
      continuous_const).mem_nhds (by simp), ?_⟩
    let N : ℕ := 2 * (Nat.floor (|p 0| + 3) + 2)
    refine (Finset.range N).finite_toSet.subset ?_
    rintro i ⟨x, hxi, hxp⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    have hx_bd : |x 0| ≤ |p 0| + 1 := by
      have := abs_sub_abs_le_abs_sub (x 0) (p 0); linarith [show |x 0 - p 0| < 1 from hxp]
    have ha_bd : |a i| ≤ |p 0| + 2 := by
      rcases hxi with ⟨h1, h2⟩
      rw [abs_le] at hx_bd ⊢
      constructor <;> linarith
    have hk_le : ((i / 2 : ℕ) : ℝ) ≤ |p 0| + 3 := by
      dsimp only [a] at ha_bd
      split_ifs at ha_bd with hev
      · rw [abs_of_nonneg (Nat.cast_nonneg _)] at ha_bd; linarith
      · have hneg : -((i / 2 : ℕ) : ℝ) - 1 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (i / 2)]
        rw [abs_of_nonpos hneg] at ha_bd; linarith
    have hk_nat : i / 2 ≤ Nat.floor (|p 0| + 3) :=
      Nat.le_floor (by exact_mod_cast hk_le)
    omega
  -- Minimum of `|deriv fX|` on each `[a i, a i + 1]` is strictly positive.
  have hmin_ex (i : ℕ) : ∃ m > 0, ∀ t ∈ Icc (a i) (a i + 1), m ≤ |deriv fX t| := by
    have hcont : Continuous (fun t => |deriv fX t|) := (hfX_cd.continuous_deriv (by simp)).abs
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨a i, left_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one)⟩ hcont.continuousOn
    have hpos : 0 < |deriv fX t₀| := abs_pos.mpr fun h0 => by have := hσ_pos t₀; rw [h0, mul_zero] at this; linarith
    exact ⟨|deriv fX t₀|, hpos, fun t ht => hmin ht⟩
  choose mi hmi_pos hmi using hmin_ex
  let v : Window 1 (R 1) := {
    order := 1
    chart := fun _ => std 1
    K := Ki
    compact := hKi_compact
    inside := fun _ _ _ => trivial
    localFinite := hKi_lf
    eps := fun i => min (1 / ((i : ℝ) + 1)) (mi i / 2)
    pos := fun i => lt_min (by positivity) (half_pos (hmi_pos i))
  }
  obtain ⟨w, hw⟩ := hopen X hXU v
  -- Construct a smooth nonnegative metric bump `c * φ` supported in `[-1, 1]` that is `w`-close to `0`.
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : R 1 → Mat 1 := fun x _ _ => β (x 0)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => β.contDiff.comp (contDiff_apply ℝ _ 0)
  have hclosed1 : IsCompact (closedBall (0 : R 1) 1) := isCompact_closedBall 0 1
  -- Finitely many `w.K j` meet `closedBall 0 1`.
  have hfin_w : {j : ℕ | (w.K j ∩ closedBall (0 : R 1) 1).Nonempty}.Finite := by
    obtain ⟨t, _, ht⟩ := hclosed1.elim_nhds_subcover (fun p => Classical.choose (w.localFinite p))
      (fun p _ => (Classical.choose_spec (w.localFinite p)).1)
    have hsub : {j : ℕ | (w.K j ∩ closedBall (0 : R 1) 1).Nonempty} ⊆
        ⋃ p ∈ t, {j : ℕ | (w.K j ∩ Classical.choose (w.localFinite p)).Nonempty} := by
      intro j ⟨q, hqj, hq1⟩
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (ht hq1)
      exact mem_iUnion₂.mpr ⟨p, hp, q, hqj, hqp⟩
    exact (t.finite_toSet.biUnion fun p _ => (Classical.choose_spec (w.localFinite p)).2).subset hsub
  -- Bound `‖jet w.order φ x‖` on compact `closedBall 0 1`.
  have hjet_cont : Continuous (fun x => ‖jet w.order φ x‖) := by
    refine (continuous_pi fun j => ?_).norm
    exact hφ_cd.continuous_iteratedFDeriv (m := j.val) (by simp)
  obtain ⟨x_max, _, hx_max⟩ := hclosed1.exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩ hjet_cont.continuousOn
  let M : ℝ := max 1 ‖jet w.order φ x_max‖
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hφ_bd : ∀ x ∈ closedBall (0 : R 1) 1, ‖jet w.order φ x‖ ≤ M :=
    fun x hx => (hx_max hx).trans (le_max_right _ _)
  let S : Finset ℕ := hfin_w.toFinset
  let c : ℝ := S.toList.foldr (fun j acc => min (w.eps j / (2 * M)) acc) (1 / (2 * M))
  have hc_pos : 0 < c := by
    have : ∀ l : List ℕ, 0 < l.foldr (fun j acc => min (w.eps j / (2 * M)) acc) (1 / (2 * M)) := fun l => by
      induction l with
      | nil => exact div_pos one_pos (mul_pos two_pos hM_pos)
      | cons hd tl ih => exact lt_min (div_pos (w.pos hd) (mul_pos two_pos hM_pos)) ih
    exact this _
  have hc_le (j : ℕ) (hj : j ∈ S) : c ≤ w.eps j / (2 * M) := by
    have : ∀ l : List ℕ, j ∈ l →
        l.foldr (fun k acc => min (w.eps k / (2 * M)) acc) (1 / (2 * M)) ≤ w.eps j / (2 * M) := fun l hl => by
      induction l with
      | nil => cases hl
      | cons hd tl ih =>
        rcases List.mem_cons.mp hl with rfl | hm
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hm)
    exact this _ (Finset.mem_toList.mpr hj)
  have hmet_cd : ContDiff ℝ ∞ (metric X (std 1)) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have heq : (fun x : R 1 => metric X (std 1) x i j) =
        fun x => fderiv ℝ X x (basisVector i) 0 * fderiv ℝ X x (basisVector j) 0 := by
      funext x; change ∑ r : Fin 1, _ = _; simp; rfl
    rw [heq]
    have hcomp (k : Fin 1) : ContDiff ℝ ∞ (fun x : R 1 => fderiv ℝ X x (basisVector k) 0) :=
      (contDiff_apply ℝ _ 0).comp
        ((ContinuousLinearMap.apply ℝ (R 1) (basisVector k)).contDiff.comp (hX_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)))
    exact (hcomp i).mul (hcomp j)
  let h : Tensors 1 (R 1) := fun _ x i j => metric X (std 1) x i j + c * φ x i j
  have hh_sm : SmoothTensor h := by
    refine ⟨fun ch => ?_, fun _ _ _ i j => by rw [Fin.eq_zero i, Fin.eq_zero j], fun ch d x _ _ i j => ?_⟩
    · rw [r1_chart_eq ch]
      have hsum : h (std 1) = metric X (std 1) + c • φ := by funext x a b; rfl
      rw [hsum]
      exact (hmet_cd.add (hφ_cd.const_smul c)).contDiffOn
    · rw [r1_chart_eq ch, r1_chart_eq d]
      have hJ : J (std 1) (std 1) x 0 0 = 1 := by
        change fderiv ℝ (id : R 1 → R 1) x (basisVector 0) 0 = 1
        simp [basisVector]
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Fin.sum_univ_one, hJ, one_mul]; rfl
  have hh_close : Close w (metric X) h := by
    intro j p hp
    rw [r1_chart_eq (w.chart j)]
    change ‖jet w.order (metric X (std 1)) p - jet w.order (h (std 1)) p‖ < w.eps j
    have hsub_eq : jet w.order (metric X (std 1)) p - jet w.order (h (std 1)) p =
        -(c • jet w.order φ p) := by
      funext k
      have hsum : h (std 1) = metric X (std 1) + fun y => c • φ y := by funext x a b; rfl
      have hsmul : (fun y => c • φ y) = c • φ := rfl
      rw [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
      dsimp only [jet]
      rw [hsum, iteratedFDeriv_add_apply
          (hmet_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          ((hφ_cd.const_smul c).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        hsmul, iteratedFDeriv_const_smul_apply (f := φ) (hφ_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      abel
    rw [hsub_eq, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
    by_cases hp1 : p ∈ closedBall (0 : R 1) 1
    · have hjS : j ∈ S := hfin_w.mem_toFinset.mpr ⟨p, hp, hp1⟩
      have h1 : c * ‖jet w.order φ p‖ ≤ (w.eps j / (2 * M)) * M :=
        mul_le_mul (hc_le j hjS) (hφ_bd p hp1) (norm_nonneg _)
          (div_nonneg (w.pos j).le (mul_pos two_pos hM_pos).le)
      have h2 : (w.eps j / (2 * M)) * M = w.eps j / 2 := by field_simp [hM_pos.ne']
      linarith [w.pos j]
    · have hp_gt : 1 < |p 0| := by
        rw [mem_closedBall_zero_iff] at hp1
        have hn : ‖p‖ = |p 0| := le_antisymm
          ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by rw [Fin.eq_zero i]; rfl)
          (by simpa using norm_le_pi_norm p 0)
        linarith
      have hev : φ =ᶠ[𝓝 p] 0 := by
        have ho : IsOpen {x : R 1 | 1 < |x 0|} := isOpen_lt continuous_const (continuous_apply 0).abs
        filter_upwards [ho.mem_nhds hp_gt] with x hx
        funext a b
        exact β.zero_of_le_dist (by simpa [β, Real.dist_eq] using le_of_lt hx)
      have hzero : jet w.order φ p = 0 := Nash.jet_zero hev
      rw [hzero, norm_zero, mul_zero]; exact w.pos j
  -- Obtain the purported realization `Y ∈ U`!
  obtain ⟨Y, hYU, hcloseY, hsame⟩ := hw h hh_sm hh_close
  have hY : Immersion 1 Y := himm Y hYU
  have hY_cd : ContDiff ℝ ∞ Y := by simpa [localMap, std, contDiffOn_univ] using hY.1 (std 1)
  let fY : ℝ → ℝ := fun t => Y ![t] 0
  have hfY_cd : ContDiff ℝ ∞ fY := (contDiff_apply ℝ _ 0).comp (hY_cd.comp contDiff_vec1)
  -- For EVERY `t ∈ ℝ`, find a tile `Ki i` containing `![t]`, giving `|deriv fY t - deriv fX t| < |deriv fX t| / 2`.
  have hclose_tile (i : ℕ) (t : ℝ) (ht : t ∈ Icc (a i) (a i + 1)) :
      |fX t - fY t| < v.eps i ∧ |deriv fX t - deriv fY t| < v.eps i := by
    have hcl := hcloseY i ![t] ht
    change ‖jet 1 X ![t] - jet 1 Y ![t]‖ < v.eps i at hcl
    have hsub_j (j : Fin 2) : ‖iteratedFDeriv ℝ j.val (X - Y) ![t]‖ < v.eps i := by
      have hlt : ‖(jet 1 X ![t] - jet 1 Y ![t]) j‖ < v.eps i :=
        (norm_le_pi_norm (jet 1 X ![t] - jet 1 Y ![t]) j).trans_lt hcl
      have heq : (jet 1 X ![t] - jet 1 Y ![t]) j = iteratedFDeriv ℝ j.val (X - Y) ![t] := by
        rw [Pi.sub_apply]; dsimp only [jet]
        exact (iteratedFDeriv_sub_apply (hX_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hY_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).symm
      rwa [← heq]
    have h0 := hsub_j ⟨0, by omega⟩
    rw [norm_iteratedFDeriv_r1_eq (X - Y) (hX_cd.sub hY_cd) 0 t, iteratedDeriv_zero] at h0
    have h1 := hsub_j ⟨1, by omega⟩
    rw [norm_iteratedFDeriv_r1_eq (X - Y) (hX_cd.sub hY_cd) 1 t, iteratedDeriv_one] at h1
    have hdsub : deriv (fun s => (X - Y) ![s] 0) t = deriv fX t - deriv fY t := by
      have : (fun s => (X - Y) ![s] 0) = fX - fY := rfl
      rw [this]; exact deriv_sub (hfX_cd.differentiable (by simp) t) (hfY_cd.differentiable (by simp) t)
    rw [hdsub] at h1
    exact ⟨h0, h1⟩
  -- Every `t : ℝ` belongs to some tile `Ki i`, hence `σ * deriv fY t > 0` EVERYWHERE!
  have htile_cover (t : ℝ) : ∃ i : ℕ, t ∈ Icc (a i) (a i + 1) := by
    by_cases ht : 0 ≤ t
    · let k : ℕ := Nat.floor t
      refine ⟨2 * k, ?_, ?_⟩
      · simp only [a, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right k two_pos]
        exact Nat.floor_le ht
      · simp only [a, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right k two_pos]
        exact (Nat.lt_floor_add_one t).le
    · push Not at ht
      let k : ℕ := Nat.floor (-t)
      refine ⟨2 * k + 1, ?_, ?_⟩
      · have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp only [a, hm, ↓reduceIte, hd]
        linarith [Nat.lt_floor_add_one (-t)]
      · have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp only [a, hm, ↓reduceIte, hd]
        linarith [Nat.floor_le (show 0 ≤ -t by linarith)]
  have hσ_Y_pos (t : ℝ) : 0 < σ * deriv fY t := by
    obtain ⟨i, hi⟩ := htile_cover t
    have hdiff := (hclose_tile i t hi).2
    have hle : v.eps i ≤ mi i / 2 := min_le_right _ _
    have hmi_le : mi i ≤ |deriv fX t| := hmi i t hi
    have hlt : |deriv fX t - deriv fY t| < |deriv fX t| / 2 := by linarith
    have habsX : |deriv fX t| = σ * deriv fX t := by
      have h1 : |σ| = 1 := by
        have := sq_eq_one_iff.mp hσ_sq; rcases this with rfl | rfl <;> norm_num
      rw [← abs_of_pos (hσ_pos t), abs_mul, h1, one_mul]
    have hlt' : |σ * (deriv fX t - deriv fY t)| < (σ * deriv fX t) / 2 := by
      have h1 : |σ| = 1 := by
        have := sq_eq_one_iff.mp hσ_sq; rcases this with rfl | rfl <;> norm_num
      rw [abs_mul, h1, one_mul, ← habsX]; exact hlt
    have h2 := (abs_lt.mp hlt').2
    rw [mul_sub] at h2
    have hpos_t : 0 < σ * deriv fX t := hσ_pos t
    linarith
  -- Metric identity `(deriv fY t)² = (deriv fX t)² + c * β t`, hence `σ * deriv fY t = √((deriv fX t)² + c * β t)`.
  have hmet_sq (t : ℝ) : (deriv fY t) ^ 2 = (deriv fX t) ^ 2 + c * β t := by
    have h00 := congrFun (congrFun (hsame (std 1) (mem_univ (![t] : R 1))) 0) 0
    change ∑ r : Fin 1, fderiv ℝ Y ![t] (basisVector 0) r * fderiv ℝ Y ![t] (basisVector 0) r =
        (∑ r : Fin 1, fderiv ℝ X ![t] (basisVector 0) r * fderiv ℝ X ![t] (basisVector 0) r) + c * β t at h00
    simp only [Fin.sum_univ_one] at h00
    rw [r1_deriv_eq_fderiv Y hY_cd t, r1_deriv_eq_fderiv X hX_cd t]
    linarith [sq (fderiv ℝ Y ![t] (basisVector 0) 0), sq (fderiv ℝ X ![t] (basisVector 0) 0)]
  have hσ_Y_eq (t : ℝ) : σ * deriv fY t = Real.sqrt ((deriv fX t) ^ 2 + c * β t) := by
    have hsq : (σ * deriv fY t) ^ 2 = (deriv fX t) ^ 2 + c * β t := by
      rw [mul_pow, hσ_sq, one_mul, hmet_sq t]
    rw [← hsq, Real.sqrt_sq (hσ_Y_pos t).le]
  -- On `[1, ∞)` and `(-∞, -1]`, `β t = 0`, so `deriv fY t = deriv fX t`, hence `fY - fX` is constant!
  have hderiv_eq_out (t : ℝ) (ht : 1 ≤ |t|) : deriv fY t = deriv fX t := by
    have hβ0 : β t = 0 := β.zero_of_le_dist (by simpa [β, Real.dist_eq] using ht)
    have h1 := hσ_Y_eq t
    rw [hβ0, mul_zero, add_zero, Real.sqrt_sq_eq_abs] at h1
    have h2 : |deriv fX t| = σ * deriv fX t := by
      have habs : |σ| = 1 := by rcases sq_eq_one_iff.mp hσ_sq with rfl | rfl <;> norm_num
      rw [← abs_of_pos (hσ_pos t), abs_mul, habs, one_mul]
    rw [h2] at h1
    have hσ_ne : σ ≠ 0 := fun h0 => by rw [h0] at hσ_sq; norm_num at hσ_sq
    exact mul_left_cancel₀ hσ_ne h1
  have hf_eq_right (t : ℝ) (ht : 1 ≤ t) : fY t - fX t = fY 1 - fX 1 :=
    (convex_Ici (1 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fY - fX)
      (fun s _ => ((hfY_cd.differentiable (by simp) s).sub (hfX_cd.differentiable (by simp) s)).differentiableWithinAt)
      (fun s hs => by
        have hd0 : HasDerivAt (fY - fX) 0 s := by
          have h1 := ((hfY_cd.differentiable (by simp) s).hasDerivAt).sub ((hfX_cd.differentiable (by simp) s).hasDerivAt)
          rwa [hderiv_eq_out s (by rw [abs_of_nonneg (by linarith [Set.mem_Ici.mp hs])]; exact hs), sub_self] at h1
        rw [hd0.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 1 s hs)]
        ext; simp)
      ht (show (1 : ℝ) ∈ Ici 1 from le_rfl)
  have hf_eq_left (t : ℝ) (ht : t ≤ -1) : fY t - fX t = fY (-1) - fX (-1) :=
    (convex_Iic (-1 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fY - fX)
      (fun s _ => ((hfY_cd.differentiable (by simp) s).sub (hfX_cd.differentiable (by simp) s)).differentiableWithinAt)
      (fun s hs => by
        have hd0 : HasDerivAt (fY - fX) 0 s := by
          have h1 := ((hfY_cd.differentiable (by simp) s).hasDerivAt).sub ((hfX_cd.differentiable (by simp) s).hasDerivAt)
          have habs : 1 ≤ |s| := by rw [abs_of_nonpos (by linarith [Set.mem_Iic.mp hs])]; linarith [Set.mem_Iic.mp hs]
          rwa [hderiv_eq_out s habs, sub_self] at h1
        rw [hd0.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic (-1) s hs)]
        ext; simp)
      ht (show (-1 : ℝ) ∈ Iic (-1) from le_rfl)
  -- Because `v.eps i ≤ 1 / (i + 1) → 0`, both constants at `+∞` and `-∞` MUST be `0`!
  have hright_zero : fY 1 - fX 1 = 0 := by
    by_contra hne0
    have hpos : 0 < |fY 1 - fX 1| := abs_pos.mpr hne0
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |fY 1 - fX 1|)
    let m : ℕ := max k 1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right k 1
    have hcl := (hclose_tile (2 * m) (m : ℝ) (by
      simp only [a, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right m two_pos]
      exact ⟨le_rfl, by linarith⟩)).1
    have hve : v.eps (2 * m) ≤ 1 / ((2 * m : ℕ) + 1 : ℝ) := min_le_left _ _
    have heq := hf_eq_right (m : ℝ) hm1
    have habs_eq : |fX (m : ℝ) - fY (m : ℝ)| = |fY 1 - fX 1| := by
      rw [abs_sub_comm, heq]
    have hbound : 1 / ((2 * m : ℕ) + 1 : ℝ) < |fY 1 - fX 1| := by
      have hm_gt : 1 / |fY 1 - fX 1| < (2 * m : ℕ) + 1 := by
        have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left k 1
        push_cast; linarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hpos).mp hm_gt
      linarith
    linarith
  have hleft_zero : fY (-1) - fX (-1) = 0 := by
    by_contra hne0
    have hpos : 0 < |fY (-1) - fX (-1)| := abs_pos.mpr hne0
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |fY (-1) - fX (-1)|)
    let m : ℕ := max k 1
    have hm1 : -((m : ℝ) + 1) ≤ -1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right k 1
      linarith
    have hcl := (hclose_tile (2 * m + 1) (-((m : ℝ) + 1)) (by
      have hm : (2 * m + 1) % 2 ≠ 0 := by omega
      have hd : (2 * m + 1) / 2 = m := by omega
      simp only [a, hm, ↓reduceIte, hd]
      exact ⟨by linarith, by linarith⟩)).1
    have hve : v.eps (2 * m + 1) ≤ 1 / ((2 * m + 1 : ℕ) + 1 : ℝ) := min_le_left _ _
    have heq := hf_eq_left (-((m : ℝ) + 1)) hm1
    have habs_eq : |fX (-((m : ℝ) + 1)) - fY (-((m : ℝ) + 1))| = |fY (-1) - fX (-1)| := by
      rw [abs_sub_comm, heq]
    have hbound : 1 / ((2 * m + 1 : ℕ) + 1 : ℝ) < |fY (-1) - fX (-1)| := by
      have hm_gt : 1 / |fY (-1) - fX (-1)| < (2 * m + 1 : ℕ) + 1 := by
        have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left k 1
        push_cast; linarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hpos).mp hm_gt
      linarith
    linarith
  -- Yet `∫_{-1}^1 σ (deriv fY t - deriv fX t) dt` is simultaneously `0` (by FTC) and `> 0` (since `c β ≥ 0` and `> 0` on `[-1/2, 1/2]`)!
  let g : ℝ → ℝ := fun t => σ * (deriv fY t - deriv fX t)
  have hg_cont : Continuous g :=
    continuous_const.mul ((hfY_cd.continuous_deriv (by simp)).sub (hfX_cd.continuous_deriv (by simp)))
  have hint_zero : ∫ t in (-1 : ℝ)..1, g t = 0 := by
    have hhas : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s => σ * (fY s - fX s)) (g t) t :=
      fun t _ => (((hfY_cd.differentiable (by simp) t).hasDerivAt).sub
        ((hfX_cd.differentiable (by simp) t).hasDerivAt)).const_mul σ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas (hg_cont.intervalIntegrable (-1) 1)]
    rw [hright_zero, hleft_zero]; ring
  have hg_nn (t : ℝ) : 0 ≤ g t := by
    have h1 : g t = Real.sqrt ((deriv fX t) ^ 2 + c * β t) - Real.sqrt ((deriv fX t) ^ 2) := by
      dsimp only [g]
      have hYeq := hσ_Y_eq t
      have hXeq : σ * deriv fX t = Real.sqrt ((deriv fX t) ^ 2) := by
        have hsq : (σ * deriv fX t) ^ 2 = (deriv fX t) ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
        rw [← hsq, Real.sqrt_sq (hσ_pos t).le]
      linarith
    rw [h1, sub_nonneg]
    have hnn : 0 ≤ c * β t := mul_nonneg hc_pos.le β.nonneg
    exact Real.sqrt_le_sqrt (by linarith)
  have hint_pos : 0 < ∫ t in (-1 : ℝ)..1, g t := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-1) (-(1 / 2)))
      (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2)) (1 / 2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-1) (1 / 2))
      (hg_cont.intervalIntegrable (μ := volume) (1 / 2) 1)
    have hnn1 : 0 ≤ ∫ t in (-1 : ℝ)..(-(1 / 2)), g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => hg_nn t
    have hnn3 : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => hg_nn t
    have hmid_pos : 0 < ∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t := by
      have hpos_on : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), 0 < g t := fun t ht => by
        have hβ1 : β t = 1 := β.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ht)
        have h1 : g t = Real.sqrt ((deriv fX t) ^ 2 + c) - Real.sqrt ((deriv fX t) ^ 2) := by
          dsimp only [g]
          have hYeq := hσ_Y_eq t
          rw [hβ1, mul_one] at hYeq
          have hXeq : σ * deriv fX t = Real.sqrt ((deriv fX t) ^ 2) := by
            have hsq : (σ * deriv fX t) ^ 2 = (deriv fX t) ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
            rw [← hsq, Real.sqrt_sq (hσ_pos t).le]
          linarith
        rw [h1, sub_pos]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).exists_isMinOn
        ⟨0, by norm_num, by norm_num⟩ hg_cont.continuousOn
      have hle : ∫ _ in (-(1 / 2) : ℝ)..(1 / 2), g t₀ ≤ ∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _) fun t ht => hmin ht
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith [hpos_on t₀ ht₀]
    linarith
  linarith

/-- **POSITIVE compact-set (weak `C^∞`) openness on `M = ℝ¹` at `q = s_1 = 1`**:
contrasting directly with `not_locallyOpen_one_one_real`, on ANY compact `K ⊂ ℝ¹`, any order `m`,
and any `ε > 0`, every global smooth Riemannian metric `h` on `ℝ¹` that is `C^m`-close to
`metric X` on a compact `K'` is globally realized (`same (metric Y) h`) by a smooth immersion
`Y : ℝ¹ → ℝ¹` that is `C^m`-close to `X` on `K`, via explicit quadrature
`Y(x) = X(0) + ∫₀^{x 0} σ √(h(t)) dt`. -/
theorem compact_open_one_one_real {X : R 1 → R 1} (hX : Immersion 1 X)
    (K : Set (R 1)) (hK : IsCompact K) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K' : Set (R 1)) (δ : ℝ), IsCompact K' ∧ 0 < δ ∧
      ∀ h : Tensors 1 (R 1), SmoothTensor h →
        (∀ p ∈ K', ‖jet m (metric X (std 1)) p - jet m (h (std 1)) p‖ < δ) →
        (∀ t : ℝ, 0 < h (std 1) ![t] 0 0) →
        ∃ Y : R 1 → R 1, Immersion 1 Y ∧ same (metric Y) h ∧
          ∀ p ∈ K, ‖jet m (localMap X (std 1)) p - jet m (localMap Y (std 1)) p‖ < ε := by
  have hX_cd : ContDiff ℝ ∞ X := by simpa [localMap, std, contDiffOn_univ] using hX.1 (std 1)
  let fX : ℝ → ℝ := fun t => X ![t] 0
  have hfX_cd : ContDiff ℝ ∞ fX := (contDiff_apply ℝ _ 0).comp (hX_cd.comp contDiff_vec1)
  obtain ⟨σ, hσ_sq, hσ_pos⟩ := r1_immersion_const_sign hX
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : R 1)
  let rad : ℝ := max 1 R₀
  have hR1 : 1 ≤ rad := le_max_left _ _
  have hK_sub : K ⊆ closedBall (0 : R 1) rad := Set.Subset.trans hR₀ (closedBall_subset_closedBall (le_max_right _ _))
  let g₀ : ℝ → ℝ := fun t => metric X (std 1) ![t] 0 0
  have hg₀_eq (t : ℝ) : g₀ t = (deriv fX t) ^ 2 := by
    change ∑ r : Fin 1, fderiv ℝ X ![t] (basisVector 0) r * fderiv ℝ X ![t] (basisVector 0) r = _
    simp only [Fin.sum_univ_one, sq]
    rw [r1_deriv_eq_fderiv X hX_cd t]
  have hg₀_cd : ContDiff ℝ ∞ g₀ := by
    have heq : g₀ = fun t => (deriv fX t) ^ 2 := funext hg₀_eq
    rw [heq]; exact ((contDiff_infty_iff_deriv.mp hfX_cd).2).pow 2
  have hg₀_pos (t : ℝ) : 0 < g₀ t := by
    rw [hg₀_eq t]
    exact sq_pos_of_ne_zero fun h0 => by have := hσ_pos t; rw [h0, mul_zero] at this; linarith
  let F : ℝ → ℝ := fun u => σ * Real.sqrt u
  have hF_cd : ContDiffOn ℝ ∞ F (Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.sqrt fun _ hu => ne_of_gt hu)
  have hFg₀_eq (t : ℝ) : F (g₀ t) = deriv fX t := by
    dsimp only [F]; rw [hg₀_eq t, Real.sqrt_sq_eq_abs]
    have habs : |σ| = 1 := by rcases sq_eq_one_iff.mp hσ_sq with rfl | rfl <;> norm_num
    have h1 : |deriv fX t| = σ * deriv fX t := by
      rw [← abs_of_pos (hσ_pos t), abs_mul, habs, one_mul]
    rw [h1, ← mul_assoc, ← sq, hσ_sq, one_mul]
  have hrad_pos : 0 < rad := lt_of_lt_of_le one_pos hR1
  obtain ⟨δ, hδ_pos, hδ⟩ := comp_iteratedDeriv_uniform_close (K := Icc (-rad) rad) isCompact_Icc
    m F hF_cd g₀ hg₀_cd (fun t _ => hg₀_pos t) (ε / (2 * rad)) (div_pos hε (mul_pos two_pos hrad_pos))
  refine ⟨closedBall (0 : R 1) rad, δ, isCompact_closedBall 0 rad, hδ_pos, fun h hh_sm hclose hpos => ?_⟩
  have hh_cd : ContDiff ℝ ∞ (h (std 1)) := by simpa [std, contDiffOn_univ] using hh_sm.1 (std 1)
  have hmet_cd : ContDiff ℝ ∞ (metric X (std 1)) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have heq : (fun x : R 1 => metric X (std 1) x i j) =
        fun x => fderiv ℝ X x (basisVector i) 0 * fderiv ℝ X x (basisVector j) 0 := by
      funext x; change ∑ r : Fin 1, _ = _; simp; rfl
    rw [heq]
    have hcomp (k : Fin 1) : ContDiff ℝ ∞ (fun x : R 1 => fderiv ℝ X x (basisVector k) 0) :=
      (contDiff_apply ℝ _ 0).comp
        ((ContinuousLinearMap.apply ℝ (R 1) (basisVector k)).contDiff.comp (hX_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)))
    exact (hcomp i).mul (hcomp j)
  let g : ℝ → ℝ := fun t => h (std 1) ![t] 0 0
  have hg_cd : ContDiff ℝ ∞ g :=
    (contDiff_apply ℝ _ 0).comp ((contDiff_apply ℝ _ 0).comp (hh_cd.comp contDiff_vec1))
  have hFg_cd : ContDiff ℝ ∞ (F ∘ g) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (hF_cd.contDiffAt (isOpen_Ioi.mem_nhds (hpos t))).comp t hg_cd.contDiffAt
  -- Construct `fY t = fX 0 + ∫ s in 0..t, F (g s)` and `Y x = ![fY (x 0)]`.
  let fY : ℝ → ℝ := fun t => fX 0 + ∫ s in (0 : ℝ)..t, F (g s)
  have hfY_hasDeriv (t : ℝ) : HasDerivAt fY (F (g t)) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hFg_cd.continuous.intervalIntegrable 0 t)
      (hFg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hFg_cd.continuous.continuousAt
    simpa [fY] using h1.const_add (fX 0)
  have hfY_deriv : deriv fY = F ∘ g := funext fun t => (hfY_hasDeriv t).deriv
  have hfY_cd : ContDiff ℝ ∞ fY :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hfY_hasDeriv t).differentiableAt, by rw [hfY_deriv]; exact hFg_cd⟩
  let Y : R 1 → R 1 := fun x => ![fY (x 0)]
  have hY_cd : ContDiff ℝ ∞ Y := contDiff_pi.mpr fun i => by
    have heq : (fun x : R 1 => Y x i) = fY ∘ fun x : R 1 => x 0 := funext fun x => by rw [Fin.eq_zero i]; rfl
    rw [heq]; exact hfY_cd.comp (contDiff_apply ℝ _ 0)
  have hY_imm : Immersion 1 Y := by
    refine ⟨fun c => by rw [r1_chart_eq c]; exact hY_cd.contDiffOn, fun c x _ => ?_⟩
    rw [r1_chart_eq c]
    have hx : ![x 0] = x := funext fun i => by rw [Fin.eq_zero i]; rfl
    have hne : fderiv ℝ Y x (basisVector 0) 0 ≠ 0 := by
      rw [← hx, ← r1_deriv_eq_fderiv Y hY_cd (x 0)]
      change deriv fY (x 0) ≠ 0
      rw [hfY_deriv]; dsimp only [Function.comp_apply, F]
      have hσ_ne : σ ≠ 0 := fun h0 => by rw [h0] at hσ_sq; norm_num at hσ_sq
      exact mul_ne_zero hσ_ne (Real.sqrt_ne_zero'.mpr (hpos (x 0)))
    intro u v huv
    funext i; rw [Fin.eq_zero i]
    have hlin (w : R 1) : fderiv ℝ Y x w 0 = w 0 * fderiv ℝ Y x (basisVector 0) 0 := by
      have hw : w = w 0 • basisVector 0 := funext fun a => by rw [Fin.eq_zero a]; simp [basisVector]
      conv_lhs => rw [hw]
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : fderiv ℝ Y x u 0 = fderiv ℝ Y x v 0 := congrFun huv 0
    rw [hlin u, hlin v] at h0
    exact mul_right_cancel₀ hne h0
  have hY_same : same (metric Y) h := by
    intro c x _
    rw [r1_chart_eq c]
    funext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have hx : ![x 0] = x := funext fun a => by rw [Fin.eq_zero a]; rfl
    change ∑ r : Fin 1, fderiv ℝ Y x (basisVector 0) r * fderiv ℝ Y x (basisVector 0) r = h (std 1) x 0 0
    simp only [Fin.sum_univ_one]
    rw [← hx, ← r1_deriv_eq_fderiv Y hY_cd (x 0)]
    change deriv fY (x 0) * deriv fY (x 0) = g (x 0)
    rw [hfY_deriv]; dsimp only [Function.comp_apply, F]
    calc (σ * Real.sqrt (g (x 0))) * (σ * Real.sqrt (g (x 0)))
        = σ ^ 2 * (Real.sqrt (g (x 0))) ^ 2 := by ring
      _ = 1 * g (x 0) := by rw [hσ_sq, Real.sq_sqrt (hpos (x 0)).le]
      _ = g (x 0) := one_mul _
  -- Check `C^m`-closeness of `F ∘ g` to `F ∘ g₀` on `[-rad, rad]`, hence `X` to `Y` on `K`!
  have hg_close : ∀ t ∈ Icc (-rad) rad, ∀ j ≤ m, |iteratedDeriv j g t - iteratedDeriv j g₀ t| < δ := by
    intro t ht j hj
    have hp_in : (![t] : R 1) ∈ closedBall (0 : R 1) rad := by
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => by
        rw [Fin.eq_zero i]; simp only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_le]; exact ht
    have hcl := hclose ![t] hp_in
    have hlt : ‖(jet m (metric X (std 1)) ![t] - jet m (h (std 1)) ![t]) ⟨j, Nat.lt_succ_of_le hj⟩‖ < δ :=
      (norm_le_pi_norm _ ⟨j, Nat.lt_succ_of_le hj⟩).trans_lt hcl
    have heq : (jet m (metric X (std 1)) ![t] - jet m (h (std 1)) ![t]) ⟨j, Nat.lt_succ_of_le hj⟩ =
        iteratedFDeriv ℝ j (metric X (std 1) - h (std 1)) ![t] := by
      rw [Pi.sub_apply]; dsimp only [jet]
      exact (iteratedFDeriv_sub_apply (hmet_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hh_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).symm
    rw [heq] at hlt
    have hle := abs_iteratedDeriv_le_norm_mat1 (metric X (std 1) - h (std 1)) (hmet_cd.sub hh_cd) j t
    have hdsub : iteratedDeriv j (fun s => (metric X (std 1) - h (std 1)) ![s] 0 0) t =
        iteratedDeriv j g₀ t - iteratedDeriv j g t := by
      have : (fun s => (metric X (std 1) - h (std 1)) ![s] 0 0) = g₀ - g := rfl
      rw [this]
      exact iteratedDeriv_sub (hg₀_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hg_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hdsub, abs_sub_comm] at hle
    exact hle.trans_lt hlt
  have hFg_close := (hδ g hg_cd hg_close).2
  refine ⟨Y, hY_imm, hY_same, fun p hp => ?_⟩
  have hpR : p ∈ closedBall (0 : R 1) rad := hK_sub hp
  have hp_icc : p 0 ∈ Icc (-rad) rad := by
    rw [mem_closedBall_zero_iff] at hpR
    have h1 := norm_le_pi_norm p 0
    rw [Real.norm_eq_abs] at h1
    exact abs_le.mp (h1.trans hpR)
  change ‖jet m X p - jet m Y p‖ < ε
  rw [pi_norm_lt_iff hε]
  intro j
  have hp_eq : ![p 0] = p := funext fun a => by rw [Fin.eq_zero a]; rfl
  have heq : (jet m X p - jet m Y p) j = iteratedFDeriv ℝ j.val (X - Y) ![p 0] := by
    rw [Pi.sub_apply, hp_eq]; dsimp only [jet]
    exact (iteratedFDeriv_sub_apply (hX_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hY_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).symm
  rw [heq, norm_iteratedFDeriv_r1_eq (X - Y) (hX_cd.sub hY_cd) j.val (p 0)]
  have hfun_eq : (fun s => (X - Y) ![s] 0) = fX - fY := rfl
  rw [hfun_eq]
  cases hj : j.val with
  | zero =>
    rw [iteratedDeriv_zero, Pi.sub_apply]
    have hftc : fX (p 0) - fY (p 0) = ∫ s in (0 : ℝ)..(p 0), (F (g₀ s) - F (g s)) := by
      have hhas : ∀ s ∈ uIcc (0 : ℝ) (p 0), HasDerivAt (fun u => fX u - fY u) (F (g₀ s) - F (g s)) s :=
        fun s _ => by
          have h1 := (hfX_cd.differentiable (by simp) s).hasDerivAt
          rw [← hFg₀_eq s] at h1
          exact h1.sub (hfY_hasDeriv s)
      have hint : IntervalIntegrable (fun s => F (g₀ s) - F (g s)) volume 0 (p 0) :=
        (((hfX_cd.continuous_deriv (by simp)).congr fun s => (hFg₀_eq s).symm).sub
          hFg_cd.continuous).intervalIntegrable 0 (p 0)
      have heq' := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint
      have h0 : fX 0 - fY 0 = 0 := by simp [fY]
      linarith
    rw [hftc]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) (p 0), ‖F (g₀ s) - F (g s)‖ ≤ ε / (2 * rad) := fun s hs => by
      have hs_icc : s ∈ Icc (-rad) rad := by
        have hu := uIoc_subset_uIcc hs
        rcases le_total 0 (p 0) with h0p | hp0
        · rw [uIcc_of_le h0p] at hu; exact ⟨by linarith [hp_icc.1, hu.1], by linarith [hp_icc.2, hu.2]⟩
        · rw [uIcc_of_ge hp0] at hu; exact ⟨by linarith [hp_icc.1, hu.1], by linarith [hp_icc.2, hu.2]⟩
      have hlt := hFg_close s hs_icc 0 (Nat.zero_le m)
      simp only [iteratedDeriv_zero, Function.comp_apply] at hlt
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hlt.le
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero] at hnorm_le
    have hRp : |p 0| ≤ rad := abs_le.mpr hp_icc
    have hmul : (ε / (2 * rad)) * |p 0| ≤ (ε / (2 * rad)) * rad :=
      mul_le_mul_of_nonneg_left hRp (by positivity)
    have hhalf : (ε / (2 * rad)) * rad = ε / 2 := by field_simp [show rad ≠ 0 by linarith]
    linarith
  | succ k =>
    have hkm : k ≤ m := by have := j.isLt; omega
    have hderiv_sub : deriv (fX - fY) = F ∘ g₀ - F ∘ g := by
      funext s
      rw [Pi.sub_apply, deriv_sub (hfX_cd.differentiable (by simp) s) (hfY_cd.differentiable (by simp) s),
        ← hFg₀_eq s, hfY_deriv]; rfl
    rw [iteratedDeriv_succ', hderiv_sub]
    have hFg₀_cd : ContDiff ℝ ∞ (F ∘ g₀) := by
      have : F ∘ g₀ = deriv fX := funext hFg₀_eq
      rw [this]; exact (contDiff_infty_iff_deriv.mp hfX_cd).2
    rw [iteratedDeriv_sub (hFg₀_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hFg_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), abs_sub_comm]
    have hlt := hFg_close (p 0) hp_icc k hkm
    have hle : ε / (2 * rad) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith

end DimOneOne

/-! ### 2. Critical Dimension `(n, q) = (2, 3)`: Darboux Convex Rigidity + Elliptic/Hyperbolic Separation -/

section DimTwoThree

/-- Euclidean inner product on `R 3`. -/
def dot3 (u v : R 3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `R 3`. -/
def cross3 (u v : R 3) : R 3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cross3_0 (u v : R 3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
private lemma cross3_1 (u v : R 3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
private lemma cross3_2 (u v : R 3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma hasFDerivAt_congr_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L L' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L x) (heq : L = L') : HasFDerivAt f L' x := heq ▸ h

private lemma hasDerivAt_congr_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : F} {x : ℝ} (h : HasDerivAt f a x) (heq : a = b) : HasDerivAt f b x :=
  heq ▸ h

/-- First coordinate partial derivative `∂_x F` for `F : R 2 → R 3`. -/
def Dx (F : R 2 → R 3) (p : R 2) : R 3 := fderiv ℝ F p (basisVector 0)

/-- Second coordinate partial derivative `∂_y F` for `F : R 2 → R 3`. -/
def Dy (F : R 2 → R 3) (p : R 2) : R 3 := fderiv ℝ F p (basisVector 1)

/-- Second partial derivatives of `F : R 2 → R 3`. -/
def Dxx (F : R 2 → R 3) (p : R 2) : R 3 := Dx (Dx F) p
def Dxy (F : R 2 → R 3) (p : R 2) : R 3 := Dy (Dx F) p
def Dyx (F : R 2 → R 3) (p : R 2) : R 3 := Dx (Dy F) p
def Dyy (F : R 2 → R 3) (p : R 2) : R 3 := Dy (Dy F) p

private abbrev p2 (i : Fin 2) : R 2 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i

private abbrev p3 (i : Fin 3) : R 3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

private lemma hasDerivAt_pair_x (x y : ℝ) :
    HasDerivAt (fun s : ℝ => (![s, y] : R 2)) (basisVector 0) x := by
  have h : HasFDerivAt (fun s : ℝ => (![s, y] : R 2))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0) x :=
    hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact hasFDerivAt_id x
      · exact hasFDerivAt_const y x
  convert h.hasDerivAt using 1
  funext i; fin_cases i <;> simp [basisVector]

private lemma hasDerivAt_pair_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (![x, t] : R 2)) (basisVector 1) y := by
  have h : HasFDerivAt (fun t : ℝ => (![x, t] : R 2))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if i = 0 then 0 else ContinuousLinearMap.id ℝ ℝ) y :=
    hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact hasFDerivAt_const x y
      · exact hasFDerivAt_id y
  convert h.hasDerivAt using 1
  funext i; fin_cases i <;> simp [basisVector]

private lemma r2_chart_eq (c : Chart 2 (R 2)) : c = std 2 :=
  Subtype.ext (Set.mem_singleton_iff.mp c.property)

private lemma contDiffAt_Dx {F : R 2 → R 3} {p : R 2} (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (Dx F) p :=
  (ContinuousLinearMap.apply ℝ (R 3) (basisVector 0)).contDiff.contDiffAt.comp p
    (hF.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))

private lemma contDiffAt_Dy {F : R 2 → R 3} {p : R 2} (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (Dy F) p :=
  (ContinuousLinearMap.apply ℝ (R 3) (basisVector 1)).contDiff.contDiffAt.comp p
    (hF.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))

private lemma contDiffAt_dot3 {u v : R 2 → R 3} {p : R 2}
    (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun q => dot3 (u q) (v q)) p := by
  have hc (k : Fin 3) (f : R 2 → R 3) (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (fun q => f q k) p :=
    (contDiff_apply ℝ _ k).contDiffAt.comp p hf
  exact (((hc 0 u hu).mul (hc 0 v hv)).add ((hc 1 u hu).mul (hc 1 v hv))).add
    ((hc 2 u hu).mul (hc 2 v hv))

private lemma contDiffAt_cross3 {u v : R 2 → R 3} {p : R 2}
    (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun q => cross3 (u q) (v q)) p := by
  have hc (k : Fin 3) (f : R 2 → R 3) (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (fun q => f q k) p :=
    (contDiff_apply ℝ _ k).contDiffAt.comp p hf
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact ((hc 1 u hu).mul (hc 2 v hv)).sub ((hc 2 u hu).mul (hc 1 v hv))
  · exact ((hc 2 u hu).mul (hc 0 v hv)).sub ((hc 0 u hu).mul (hc 2 v hv))
  · exact ((hc 0 u hu).mul (hc 1 v hv)).sub ((hc 1 u hu).mul (hc 0 v hv))

/-- Schwarz mixed-partial symmetry `Dxy F p = Dyx F p` for smooth `F : R 2 → R 3`. -/
private lemma Dxy_eq_Dyx {F : R 2 → R 3} {p : R 2} (hF : ContDiffAt ℝ ∞ F p) :
    Dxy F p = Dyx F p := by
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt (by simp)
  have heq (v w : R 2) : fderiv ℝ (fun q => fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := by
    have h1 : HasFDerivAt (fun q => fderiv ℝ F q v)
        ((ContinuousLinearMap.apply ℝ (R 3) v).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      ((ContinuousLinearMap.apply ℝ (R 3) v).hasFDerivAt).comp p hfd_d.hasFDerivAt
    simpa using congrArg (fun L => L w) h1.fderiv
  change fderiv ℝ (fun q => fderiv ℝ F q (basisVector 0)) p (basisVector 1) =
    fderiv ℝ (fun q => fderiv ℝ F q (basisVector 1)) p (basisVector 0)
  rw [heq (basisVector 0) (basisVector 1), heq (basisVector 1) (basisVector 0)]
  exact hF.isSymmSndFDerivAt (by simp) (basisVector 1) (basisVector 0)

/-- Componentwise derivative of `F : R 2 → R 3` along `basisVector k`. -/
private lemma fderiv_comp_eval {F : R 2 → R 3} {p : R 2} (hF : DifferentiableAt ℝ F p)
    (v : R 2) (i : Fin 3) :
    fderiv ℝ (fun q => F q i) p v = fderiv ℝ F p v i := by
  have h1 : HasFDerivAt (fun q => F q i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ F p)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p hF.hasFDerivAt
  simpa using congrArg (fun L => L v) h1.fderiv

/-- Product rule for `dot3` along `basisVector k`. -/
private lemma fderiv_dot3 {u v : R 2 → R 3} {p : R 2}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (w : R 2) :
    fderiv ℝ (fun q => dot3 (u q) (v q)) p w =
      dot3 (fderiv ℝ u p w) (v p) + dot3 (u p) (fderiv ℝ v p w) := by
  have hd (k : Fin 3) (f : R 2 → R 3) (hf : DifferentiableAt ℝ f p) :
      HasFDerivAt (fun q => f q k) ((p3 k).comp (fderiv ℝ f p)) p :=
    (p3 k).hasFDerivAt.comp p hf.hasFDerivAt
  have hmul (k : Fin 3) :
      HasFDerivAt (fun q => u q k * v q k)
        (u p k • ((p3 k).comp (fderiv ℝ v p)) + v p k • ((p3 k).comp (fderiv ℝ u p))) p :=
    (hd k u hu).mul (hd k v hv)
  have hsum := ((hmul 0).add (hmul 1)).add (hmul 2)
  have hval := congrArg (fun L => L w) hsum.fderiv
  change fderiv ℝ (fun q => dot3 (u q) (v q)) p w = _ at hval
  rw [hval]; simp [p3, dot3]; ring

/-- Product rule for `cross3` along `basisVector k`. -/
private lemma fderiv_cross3 {u v : R 2 → R 3} {p : R 2}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (w : R 2) :
    fderiv ℝ (fun q => cross3 (u q) (v q)) p w =
      cross3 (fderiv ℝ u p w) (v p) + cross3 (u p) (fderiv ℝ v p w) := by
  have hd (k : Fin 3) (f : R 2 → R 3) (hf : DifferentiableAt ℝ f p) :
      HasFDerivAt (fun q => f q k) ((p3 k).comp (fderiv ℝ f p)) p :=
    (p3 k).hasFDerivAt.comp p hf.hasFDerivAt
  have hcd : DifferentiableAt ℝ (fun q => cross3 (u q) (v q)) p := by
    refine differentiableAt_pi.mpr fun i => ?_
    fin_cases i
    · exact ((hd 1 u hu).differentiableAt.mul (hd 2 v hv).differentiableAt).sub
        ((hd 2 u hu).differentiableAt.mul (hd 1 v hv).differentiableAt)
    · exact ((hd 2 u hu).differentiableAt.mul (hd 0 v hv).differentiableAt).sub
        ((hd 0 u hu).differentiableAt.mul (hd 2 v hv).differentiableAt)
    · exact ((hd 0 u hu).differentiableAt.mul (hd 1 v hv).differentiableAt).sub
        ((hd 1 u hu).differentiableAt.mul (hd 0 v hv).differentiableAt)
  funext i
  rw [← fderiv_comp_eval hcd w i]
  fin_cases i
  · change fderiv ℝ (fun q => cross3 (u q) (v q) 0) p w = (cross3 (fderiv ℝ u p w) (v p) + cross3 (u p) (fderiv ℝ v p w)) 0
    have h0 := ((hd 1 u hu).mul (hd 2 v hv)).sub ((hd 2 u hu).mul (hd 1 v hv))
    have hv0 := congrArg (fun L => L w) h0.fderiv
    change fderiv ℝ (fun q => cross3 (u q) (v q) 0) p w = _ at hv0
    rw [hv0]; simp [p3, cross3]; ring
  · change fderiv ℝ (fun q => cross3 (u q) (v q) 1) p w = (cross3 (fderiv ℝ u p w) (v p) + cross3 (u p) (fderiv ℝ v p w)) 1
    have h1 := ((hd 2 u hu).mul (hd 0 v hv)).sub ((hd 0 u hu).mul (hd 2 v hv))
    have hv1 := congrArg (fun L => L w) h1.fderiv
    change fderiv ℝ (fun q => cross3 (u q) (v q) 1) p w = _ at hv1
    rw [hv1]; simp [p3, cross3]; ring
  · change fderiv ℝ (fun q => cross3 (u q) (v q) 2) p w = (cross3 (fderiv ℝ u p w) (v p) + cross3 (u p) (fderiv ℝ v p w)) 2
    have h2 := ((hd 0 u hu).mul (hd 1 v hv)).sub ((hd 1 u hu).mul (hd 0 v hv))
    have hv2 := congrArg (fun L => L w) h2.fderiv
    change fderiv ℝ (fun q => cross3 (u q) (v q) 2) p w = _ at hv2
    rw [hv2]; simp [p3, cross3]; ring

/-- Pure algebraic basis expansion in `(X₁, X₂, N := X₁ × X₂)`:
`|N|² • u = ((u × X₂) · N) • X₁ + ((X₁ × u) · N) • X₂ + (u · N) • N`. -/
private lemma basis_expansion_3d (X₁ X₂ u : R 3) :
    dot3 (cross3 X₁ X₂) (cross3 X₁ X₂) • u =
      dot3 (cross3 u X₂) (cross3 X₁ X₂) • X₁ +
      dot3 (cross3 X₁ u) (cross3 X₁ X₂) • X₂ +
      dot3 u (cross3 X₁ X₂) • cross3 X₁ X₂ := by
  funext i
  fin_cases i <;> (simp [dot3, cross3]; ring)

/-- Dual Cramer expansion in `(X₁, X₂, N := X₁ × X₂)`:
`|N|² • u = (u · X₁) • (X₂ × N) + (u · X₂) • (N × X₁) + (u · N) • N`. -/
private lemma basis_expansion_dual_3d (X₁ X₂ u : R 3) :
    dot3 (cross3 X₁ X₂) (cross3 X₁ X₂) • u =
      dot3 u X₁ • cross3 X₂ (cross3 X₁ X₂) +
      dot3 u X₂ • cross3 (cross3 X₁ X₂) X₁ +
      dot3 u (cross3 X₁ X₂) • cross3 X₁ X₂ := by
  funext i
  fin_cases i <;> (simp [dot3, cross3]; ring)

/-- **Darboux Rotation-Field Rigidity** on `[-2, 2]² ⊂ ℝ²`:
for ANY smooth `X : R 2 → R 3` whose normal `N = X_x × X_y` and second fundamental form
`(L, M, N₂) = (N · X_{xx}, N · X_{xy}, N · X_{yy})` satisfy `N 2 > 0`, `L > 0`, and
`L * N₂ - M² > 0` on `[-2, 2]²`, EVERY smooth bending `V : R 2 → R 3` of `X` supported
in `[-1, 1]²` vanishes identically on `ℝ²`! -/
theorem darboux_convex_bending_zero {X V : R 2 → R 3}
    (hX : ContDiff ℝ ∞ X) (hV : ContDiff ℝ ∞ V)
    (hbend : ∀ p : R 2, linearized X V (std 2) p = 0)
    (hsupp : ∀ p : R 2, p ∉ closedBall (0 : R 2) 1 → V p = 0)
    (hN2_pos : ∀ p ∈ closedBall (0 : R 2) 2, 0 < cross3 (Dx X p) (Dy X p) 2)
    (hL_pos : ∀ p ∈ closedBall (0 : R 2) 2, 0 < dot3 (cross3 (Dx X p) (Dy X p)) (Dxx X p))
    (hK_pos : ∀ p ∈ closedBall (0 : R 2) 2,
      0 < dot3 (cross3 (Dx X p) (Dy X p)) (Dxx X p) *
            dot3 (cross3 (Dx X p) (Dy X p)) (Dyy X p) -
          (dot3 (cross3 (Dx X p) (Dy X p)) (Dxy X p)) ^ 2) :
    ∀ p : R 2, V p = 0 := by
  let N : R 2 → R 3 := fun p => cross3 (Dx X p) (Dy X p)
  have hDxX_cd : ∀ p, ContDiffAt ℝ ∞ (Dx X) p := fun p => contDiffAt_Dx hX.contDiffAt
  have hDyX_cd : ∀ p, ContDiffAt ℝ ∞ (Dy X) p := fun p => contDiffAt_Dy hX.contDiffAt
  have hDxV_cd : ∀ p, ContDiffAt ℝ ∞ (Dx V) p := fun p => contDiffAt_Dx hV.contDiffAt
  have hDyV_cd : ∀ p, ContDiffAt ℝ ∞ (Dy V) p := fun p => contDiffAt_Dy hV.contDiffAt
  have hN_cd : ∀ p, ContDiffAt ℝ ∞ N p := fun p => contDiffAt_cross3 (hDxX_cd p) (hDyX_cd p)
  have hN_sq_pos (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) : 0 < dot3 (N p) (N p) := by
    have h2 := hN2_pos p hp
    dsimp only [dot3, N]
    nlinarith [sq_nonneg (cross3 (Dx X p) (Dy X p) 0), sq_nonneg (cross3 (Dx X p) (Dy X p) 1)]
  -- Extract the 3 linearized bending equations `X₁·V₁ = 0`, `X₂·V₂ = 0`, `X₁·V₂ + X₂·V₁ = 0`.
  have hlin_eqs (p : R 2) :
      dot3 (Dx X p) (Dx V p) = 0 ∧ dot3 (Dy X p) (Dy V p) = 0 ∧
      dot3 (Dx X p) (Dy V p) + dot3 (Dy X p) (Dx V p) = 0 := by
    have h00 := congrFun (congrFun (hbend p) 0) 0
    have h11 := congrFun (congrFun (hbend p) 1) 1
    have h01 := congrFun (congrFun (hbend p) 0) 1
    change ∑ r : Fin 3, (Dx X p r * Dx V p r + Dx X p r * Dx V p r) = 0 at h00
    change ∑ r : Fin 3, (Dy X p r * Dy V p r + Dy X p r * Dy V p r) = 0 at h11
    change ∑ r : Fin 3, (Dx X p r * Dy V p r + Dy X p r * Dx V p r) = 0 at h01
    simp only [Fin.sum_univ_three] at h00 h11 h01
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [dot3] <;> linarith
  -- Define the Darboux rotation vector field `W`!
  let W : R 2 → R 3 := fun p =>
    (1 / dot3 (N p) (N p)) •
      (dot3 (Dy V p) (N p) • Dx X p - dot3 (Dx V p) (N p) • Dy X p +
        dot3 (Dx V p) (Dy X p) • N p)
  have hW_cd (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) : ContDiffAt ℝ ∞ W p := by
    have hd_cd : ContDiffAt ℝ ∞ (fun q => dot3 (N q) (N q)) p := contDiffAt_dot3 (hN_cd p) (hN_cd p)
    have hinv : ContDiffAt ℝ ∞ (fun q => (1 : ℝ) / dot3 (N q) (N q)) p :=
      contDiffAt_const.div hd_cd (ne_of_gt (hN_sq_pos p hp))
    have h1 := (contDiffAt_dot3 (hDyV_cd p) (hN_cd p)).smul (hDxX_cd p)
    have h2 := (contDiffAt_dot3 (hDxV_cd p) (hN_cd p)).smul (hDyX_cd p)
    have h3 := (contDiffAt_dot3 (hDxV_cd p) (hDyX_cd p)).smul (hN_cd p)
    exact hinv.smul ((h1.sub h2).add h3)
  -- `W` vanishes outside `closedBall 0 1`!
  have hW_supp (p : R 2) (hp : p ∉ closedBall (0 : R 2) 1) : W p = 0 := by
    have hev : V =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with q hq
      exact hsupp q hq
    have hfd : fderiv ℝ V p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have h1 : Dx V p = 0 := by dsimp only [Dx]; rw [hfd]; rfl
    have h2 : Dy V p = 0 := by dsimp only [Dy]; rw [hfd]; rfl
    simp [W, h1, h2, dot3]
  -- Open neighborhood `O := {p | 0 < dot3 (N p) (N p)}` contains `closedBall 0 2`!
  let O : Set (R 2) := {p | 0 < dot3 (N p) (N p)}
  have hO_open : IsOpen O := isOpen_lt continuous_const (contDiff_iff_contDiffAt.mpr fun p =>
    contDiffAt_dot3 (hN_cd p) (hN_cd p)).continuous
  have hball_sub_O : closedBall (0 : R 2) 2 ⊆ O := hN_sq_pos
  have hW_cd_O (p : R 2) (hp : p ∈ O) : ContDiffAt ℝ ∞ W p := by
    have hd_cd : ContDiffAt ℝ ∞ (fun q => dot3 (N q) (N q)) p := contDiffAt_dot3 (hN_cd p) (hN_cd p)
    have hinv : ContDiffAt ℝ ∞ (fun q => (1 : ℝ) / dot3 (N q) (N q)) p :=
      contDiffAt_const.div hd_cd (ne_of_gt hp)
    exact hinv.smul ((((contDiffAt_dot3 (hDyV_cd p) (hN_cd p)).smul (hDxX_cd p)).sub
      ((contDiffAt_dot3 (hDxV_cd p) (hN_cd p)).smul (hDyX_cd p))).add
      ((contDiffAt_dot3 (hDxV_cd p) (hDyX_cd p)).smul (hN_cd p)))
  -- Algebraic identity: `W × X_x = V_x` and `W × X_y = V_y` everywhere on `O`!
  have hW_cross_O (p : R 2) (hp : p ∈ O) :
      cross3 (W p) (Dx X p) = Dx V p ∧ cross3 (W p) (Dy X p) = Dy V p := by
    obtain ⟨h11, h22, h12⟩ := hlin_eqs p
    have hd_ne : dot3 (N p) (N p) ≠ 0 := ne_of_gt hp
    let u1 := cross3 (W p) (Dx X p) - Dx V p
    let u2 := cross3 (W p) (Dy X p) - Dy V p
    have hzero (u : R 3) (ha : dot3 u (Dx X p) = 0)
        (hb : dot3 u (Dy X p) = 0) (hc : dot3 u (N p) = 0) : u = 0 := by
      have hexp := basis_expansion_dual_3d (Dx X p) (Dy X p) u
      change dot3 (N p) (N p) • u =
        dot3 u (Dx X p) • cross3 (Dy X p) (N p) +
        dot3 u (Dy X p) • cross3 (N p) (Dx X p) +
        dot3 u (N p) • N p at hexp
      rw [ha, hb, hc] at hexp; simp only [zero_smul, add_zero] at hexp
      exact (smul_eq_zero.mp hexp).resolve_left hd_ne
    let W0 : R 3 :=
      dot3 (Dy V p) (N p) • Dx X p - dot3 (Dx V p) (N p) • Dy X p +
        dot3 (Dx V p) (Dy X p) • N p
    have hW_eq : dot3 (N p) (N p) • W p = W0 := by
      dsimp only [W, W0]; rw [smul_smul, mul_one_div_cancel hd_ne, one_smul]
    have hcr_scale (a b : R 3) (c : ℝ) : cross3 (c • a) b = c • cross3 a b := by
      funext i; fin_cases i <;> (simp [cross3]; ring)
    have hdot_scale (a b : R 3) (c : ℝ) : dot3 (c • a) b = c * dot3 a b := by
      simp [dot3]; ring
    have hu1 : u1 = 0 := by
      apply hzero
      · have hcr : dot3 (cross3 (W p) (Dx X p)) (Dx X p) = 0 := by simp [dot3, cross3]; ring
        have hsub : dot3 u1 (Dx X p) = dot3 (cross3 (W p) (Dx X p)) (Dx X p) - dot3 (Dx X p) (Dx V p) := by
          simp [u1, dot3]; ring
        rw [hsub, hcr, h11, sub_zero]
      · refine (mul_eq_zero.mp ?_).resolve_left hd_ne
        have hmul : dot3 (N p) (N p) * dot3 u1 (Dy X p) =
            dot3 (cross3 W0 (Dx X p)) (Dy X p) - dot3 (N p) (N p) * dot3 (Dx V p) (Dy X p) := by
          have h1 : dot3 (N p) (N p) * dot3 (cross3 (W p) (Dx X p)) (Dy X p) =
              dot3 (cross3 W0 (Dx X p)) (Dy X p) := by
            rw [← hdot_scale, ← hcr_scale, hW_eq]
          have hsub : dot3 u1 (Dy X p) = dot3 (cross3 (W p) (Dx X p)) (Dy X p) - dot3 (Dx V p) (Dy X p) := by
            simp [u1, dot3]; ring
          rw [hsub, mul_sub, h1]
        rw [hmul]; simp only [W0, N, dot3, cross3_0, cross3_1, cross3_2, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; ring
      · refine (mul_eq_zero.mp ?_).resolve_left hd_ne
        have hmul : dot3 (N p) (N p) * dot3 u1 (N p) =
            dot3 (cross3 W0 (Dx X p)) (N p) - dot3 (N p) (N p) * dot3 (Dx V p) (N p) := by
          have h1 : dot3 (N p) (N p) * dot3 (cross3 (W p) (Dx X p)) (N p) =
              dot3 (cross3 W0 (Dx X p)) (N p) := by
            rw [← hdot_scale, ← hcr_scale, hW_eq]
          have hsub : dot3 u1 (N p) = dot3 (cross3 (W p) (Dx X p)) (N p) - dot3 (Dx V p) (N p) := by
            simp [u1, dot3]; ring
          rw [hsub, mul_sub, h1]
        rw [hmul]; simp only [W0, N, dot3, cross3_0, cross3_1, cross3_2, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; ring
    have hu2 : u2 = 0 := by
      apply hzero
      · have hcr : dot3 (cross3 (W p) (Dy X p)) (Dx X p) = -dot3 (Dy X p) (Dx V p) := by
          have hzero' : dot3 (N p) (N p) * (dot3 (cross3 (W p) (Dy X p)) (Dx X p) + dot3 (Dy X p) (Dx V p)) = 0 := by
            have hmul : dot3 (N p) (N p) * (dot3 (cross3 (W p) (Dy X p)) (Dx X p) + dot3 (Dy X p) (Dx V p)) =
                dot3 (cross3 W0 (Dy X p)) (Dx X p) + dot3 (N p) (N p) * dot3 (Dy X p) (Dx V p) := by
              rw [mul_add, ← hdot_scale, ← hcr_scale, hW_eq]
            rw [hmul]; simp only [W0, N, dot3, cross3_0, cross3_1, cross3_2, Pi.add_apply, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul]; ring
          have hsum0 := (mul_eq_zero.mp hzero').resolve_left hd_ne
          linarith
        have hsub : dot3 u2 (Dx X p) = dot3 (cross3 (W p) (Dy X p)) (Dx X p) - dot3 (Dx X p) (Dy V p) := by
          simp [u2, dot3]; ring
        rw [hsub, hcr]; linarith
      · have hcr : dot3 (cross3 (W p) (Dy X p)) (Dy X p) = 0 := by simp [dot3, cross3_0, cross3_1, cross3_2]; ring
        have hsub : dot3 u2 (Dy X p) = dot3 (cross3 (W p) (Dy X p)) (Dy X p) - dot3 (Dy X p) (Dy V p) := by
          simp [u2, dot3]; ring
        rw [hsub, hcr, h22, sub_zero]
      · refine (mul_eq_zero.mp ?_).resolve_left hd_ne
        have hmul : dot3 (N p) (N p) * dot3 u2 (N p) =
            dot3 (cross3 W0 (Dy X p)) (N p) - dot3 (N p) (N p) * dot3 (Dy V p) (N p) := by
          have h1 : dot3 (N p) (N p) * dot3 (cross3 (W p) (Dy X p)) (N p) =
              dot3 (cross3 W0 (Dy X p)) (N p) := by
            rw [← hdot_scale, ← hcr_scale, hW_eq]
          have hsub : dot3 u2 (N p) = dot3 (cross3 (W p) (Dy X p)) (N p) - dot3 (Dy V p) (N p) := by
            simp [u2, dot3]; ring
          rw [hsub, mul_sub, h1]
        rw [hmul]; simp only [W0, N, dot3, cross3_0, cross3_1, cross3_2, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨sub_eq_zero.mp hu1, sub_eq_zero.mp hu2⟩
  have hW_cross (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) :
      cross3 (W p) (Dx X p) = Dx V p ∧ cross3 (W p) (Dy X p) = Dy V p :=
    hW_cross_O p (hball_sub_O hp)
  -- Differentiate `W × X_x = V_x` in `y` and `W × X_y = V_y` in `x` on `O`: `W_y × X_x = W_x × X_y`!
  have hWy_cross_Wx (p : R 2) (hp : p ∈ O) :
      cross3 (Dy W p) (Dx X p) = cross3 (Dx W p) (Dy X p) := by
    have hev1 : (fun q => cross3 (W q) (Dx X q)) =ᶠ[𝓝 p] Dx V := by
      filter_upwards [hO_open.mem_nhds hp] with q hq; exact (hW_cross_O q hq).1
    have hev2 : (fun q => cross3 (W q) (Dy X q)) =ᶠ[𝓝 p] Dy V := by
      filter_upwards [hO_open.mem_nhds hp] with q hq; exact (hW_cross_O q hq).2
    have hd1 : cross3 (Dy W p) (Dx X p) + cross3 (W p) (Dxy X p) = Dxy V p := by
      have h := congrArg (fun L => L (basisVector 1)) (hev1.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_cross3 ((hW_cd_O p hp).differentiableAt (by simp))
        ((hDxX_cd p).differentiableAt (by simp)) (basisVector 1)] at h
      exact h
    have hd2 : cross3 (Dx W p) (Dy X p) + cross3 (W p) (Dyx X p) = Dyx V p := by
      have h := congrArg (fun L => L (basisVector 0)) (hev2.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_cross3 ((hW_cd_O p hp).differentiableAt (by simp))
        ((hDyX_cd p).differentiableAt (by simp)) (basisVector 0)] at h
      exact h
    have hXsym : Dxy X p = Dyx X p := Dxy_eq_Dyx hX.contDiffAt
    have hVsym : Dxy V p = Dyx V p := Dxy_eq_Dyx hV.contDiffAt
    rw [hXsym, hVsym] at hd1
    funext i
    have h1i := congrFun hd1 i
    have h2i := congrFun hd2 i
    simp only [Pi.add_apply] at h1i h2i
    linarith
  -- Hence `W_x · N = 0` and `W_y · N = 0` on ALL of `O`!
  have hW_orth_N (p : R 2) (hp : p ∈ O) :
      dot3 (Dx W p) (N p) = 0 ∧ dot3 (Dy W p) (N p) = 0 := by
    have hcr := hWy_cross_Wx p hp
    constructor
    · have h1 := congrArg (fun v => dot3 v (Dx X p)) hcr
      simp [N, dot3, cross3] at h1 ⊢; linarith
    · have h2 := congrArg (fun v => dot3 v (Dy X p)) hcr
      simp [N, dot3, cross3] at h2 ⊢; linarith
  -- Express `W_x = a X_x + b X_y`, `W_y = c X_x - a X_y` on `O`!
  let aF : R 2 → ℝ := fun p => dot3 (cross3 (Dx W p) (Dy X p)) (N p) / dot3 (N p) (N p)
  let bF : R 2 → ℝ := fun p => dot3 (cross3 (Dx X p) (Dx W p)) (N p) / dot3 (N p) (N p)
  let cF : R 2 → ℝ := fun p => dot3 (cross3 (Dy W p) (Dy X p)) (N p) / dot3 (N p) (N p)
  have hW_expand (p : R 2) (hp : p ∈ O) :
      Dx W p = aF p • Dx X p + bF p • Dy X p ∧
      Dy W p = cF p • Dx X p - aF p • Dy X p := by
    have hd_ne : dot3 (N p) (N p) ≠ 0 := ne_of_gt hp
    obtain ⟨hxN, hyN⟩ := hW_orth_N p hp
    have hcr := hWy_cross_Wx p hp
    have hneg_a : dot3 (cross3 (Dx X p) (Dy W p)) (N p) = -dot3 (cross3 (Dx W p) (Dy X p)) (N p) := by
      have hanti : cross3 (Dx X p) (Dy W p) = -(cross3 (Dy W p) (Dx X p)) := by
        funext i; fin_cases i <;> (simp [cross3]; ring)
      rw [hanti, hcr]
      simp [dot3]; ring
    constructor
    · have hexp := basis_expansion_3d (Dx X p) (Dy X p) (Dx W p)
      rw [hxN, zero_smul, add_zero] at hexp
      funext i
      have hi := congrFun hexp i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
      dsimp only [aF, bF]
      field_simp [hd_ne]; linarith
    · have hexp := basis_expansion_3d (Dx X p) (Dy X p) (Dy W p)
      rw [hyN, zero_smul, add_zero, hneg_a] at hexp
      funext i
      have hi := congrFun hexp i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
      dsimp only [cF, aF]
      field_simp [hd_ne]; linarith
  -- Differentiate `W_x · N = 0` in `y` and `W_y · N = 0` in `x` → `c L = 2 a M + b N₂`!
  have hsecond_form (p : R 2) (hp : p ∈ O) :
      cF p * dot3 (N p) (Dxx X p) =
        2 * aF p * dot3 (N p) (Dxy X p) + bF p * dot3 (N p) (Dyy X p) := by
    have hev1 : (fun q => dot3 (Dx W q) (N q)) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hO_open.mem_nhds hp] with q hq; exact (hW_orth_N q hq).1
    have hev2 : (fun q => dot3 (Dy W q) (N q)) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hO_open.mem_nhds hp] with q hq; exact (hW_orth_N q hq).2
    have h1 : dot3 (Dxy W p) (N p) + dot3 (Dx W p) (Dy N p) = 0 := by
      have h := congrArg (fun L => L (basisVector 1)) (hev1.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_dot3 ((contDiffAt_Dx (hW_cd_O p hp)).differentiableAt (by simp))
        ((hN_cd p).differentiableAt (by simp)) (basisVector 1)] at h
      have h0 : fderiv ℝ (0 : R 2 → ℝ) p = 0 := fderiv_const_apply 0
      rw [h0] at h; simpa [Dxy, Dy] using h
    have h2 : dot3 (Dyx W p) (N p) + dot3 (Dy W p) (Dx N p) = 0 := by
      have h := congrArg (fun L => L (basisVector 0)) (hev2.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_dot3 ((contDiffAt_Dy (hW_cd_O p hp)).differentiableAt (by simp))
        ((hN_cd p).differentiableAt (by simp)) (basisVector 0)] at h
      have h0 : fderiv ℝ (0 : R 2 → ℝ) p = 0 := fderiv_const_apply 0
      rw [h0] at h; simpa [Dyx, Dx] using h
    have hWsym : Dxy W p = Dyx W p := Dxy_eq_Dyx (hW_cd_O p hp)
    rw [hWsym] at h1
    have hWN_eq : dot3 (Dx W p) (Dy N p) = dot3 (Dy W p) (Dx N p) := by linarith
    -- Weingarten identities from differentiating `Dx X · N = 0` and `Dy X · N = 0`!
    have hX1N : (fun q => dot3 (Dx X q) (N q)) = 0 := funext fun q => by
      simp [N, dot3, cross3]; ring
    have hX2N : (fun q => dot3 (Dy X q) (N q)) = 0 := funext fun q => by
      simp [N, dot3, cross3]; ring
    have hW11 : dot3 (Dxx X p) (N p) + dot3 (Dx X p) (Dx N p) = 0 := by
      have h := congrArg (fun f => fderiv ℝ f p (basisVector 0)) hX1N
      rw [fderiv_dot3 ((hDxX_cd p).differentiableAt (by simp)) ((hN_cd p).differentiableAt (by simp))] at h
      have h0 : fderiv ℝ (0 : R 2 → ℝ) p = 0 := fderiv_const_apply 0
      rw [h0] at h; simpa [Dxx, Dx] using h
    have hW12 : dot3 (Dxy X p) (N p) + dot3 (Dx X p) (Dy N p) = 0 := by
      have h := congrArg (fun f => fderiv ℝ f p (basisVector 1)) hX1N
      rw [fderiv_dot3 ((hDxX_cd p).differentiableAt (by simp)) ((hN_cd p).differentiableAt (by simp))] at h
      have h0 : fderiv ℝ (0 : R 2 → ℝ) p = 0 := fderiv_const_apply 0
      rw [h0] at h; simpa [Dxy, Dy] using h
    have hW21 : dot3 (Dyx X p) (N p) + dot3 (Dy X p) (Dx N p) = 0 := by
      have h := congrArg (fun f => fderiv ℝ f p (basisVector 0)) hX2N
      rw [fderiv_dot3 ((hDyX_cd p).differentiableAt (by simp)) ((hN_cd p).differentiableAt (by simp))] at h
      have h0 : fderiv ℝ (0 : R 2 → ℝ) p = 0 := fderiv_const_apply 0
      rw [h0] at h; simpa [Dyx, Dx] using h
    have hW22 : dot3 (Dyy X p) (N p) + dot3 (Dy X p) (Dy N p) = 0 := by
      have h := congrArg (fun f => fderiv ℝ f p (basisVector 1)) hX2N
      rw [fderiv_dot3 ((hDyX_cd p).differentiableAt (by simp)) ((hN_cd p).differentiableAt (by simp))] at h
      have h0 : fderiv ℝ (0 : R 2 → ℝ) p = 0 := fderiv_const_apply 0
      rw [h0] at h; simpa [Dyy, Dy] using h
    have hXsym : Dxy X p = Dyx X p := Dxy_eq_Dyx hX.contDiffAt
    rw [← hXsym] at hW21
    obtain ⟨hWx_eq, hWy_eq⟩ := hW_expand p hp
    rw [hWx_eq, hWy_eq] at hWN_eq
    have hdot_add_smul (α β : ℝ) (u v w : R 3) :
        dot3 (α • u + β • v) w = α * dot3 u w + β * dot3 v w := by
      dsimp only [dot3]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdot_sub_smul (α β : ℝ) (u v w : R 3) :
        dot3 (α • u - β • v) w = α * dot3 u w - β * dot3 v w := by
      dsimp only [dot3]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdot_comm (u v : R 3) : dot3 u v = dot3 v u := by dsimp only [dot3]; ring
    rw [hdot_add_smul, hdot_sub_smul] at hWN_eq
    have e11 : dot3 (Dx X p) (Dx N p) = -dot3 (Dxx X p) (N p) := by linarith
    have e12 : dot3 (Dx X p) (Dy N p) = -dot3 (Dxy X p) (N p) := by linarith
    have e21 : dot3 (Dy X p) (Dx N p) = -dot3 (Dxy X p) (N p) := by linarith
    have e22 : dot3 (Dy X p) (Dy N p) = -dot3 (Dyy X p) (N p) := by linarith
    rw [e11, e12, e21, e22] at hWN_eq
    rw [hdot_comm (N p) (Dxx X p), hdot_comm (N p) (Dxy X p), hdot_comm (N p) (Dyy X p)]
    linarith
  -- Key positivity identity: `-(W_x × W_y) 2 = (a² + b c) * N 2 ≥ 0` on `closedBall 0 2`!
  let Φ : R 2 → ℝ := fun p => -(cross3 (Dx W p) (Dy W p) 2)
  have hΦ_eq (p : R 2) (hp : p ∈ O) : Φ p = (aF p ^ 2 + bF p * cF p) * N p 2 := by
    obtain ⟨hWx_eq, hWy_eq⟩ := hW_expand p hp
    dsimp only [Φ, N]
    rw [hWx_eq, hWy_eq]
    simp [cross3]; ring
  have hΦ_nn (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) : 0 ≤ Φ p := by
    rw [hΦ_eq p (hball_sub_O hp)]
    have hL := hL_pos p hp
    have hK := hK_pos p hp
    have hN2 := hN2_pos p hp
    have hsf := hsecond_form p (hball_sub_O hp)
    have hLsq : 0 < (dot3 (N p) (Dxx X p)) ^ 2 := sq_pos_of_pos hL
    have hquad : 0 ≤ (dot3 (N p) (Dxx X p)) ^ 2 * (aF p ^ 2 + bF p * cF p) := by
      have hid : (dot3 (N p) (Dxx X p)) ^ 2 * (aF p ^ 2 + bF p * cF p) =
          (dot3 (N p) (Dxx X p) * aF p + dot3 (N p) (Dxy X p) * bF p) ^ 2 +
          (dot3 (N p) (Dxx X p) * dot3 (N p) (Dyy X p) - (dot3 (N p) (Dxy X p)) ^ 2) * bF p ^ 2 := by
        calc (dot3 (N p) (Dxx X p)) ^ 2 * (aF p ^ 2 + bF p * cF p)
            = (dot3 (N p) (Dxx X p)) ^ 2 * aF p ^ 2 +
              dot3 (N p) (Dxx X p) * bF p * (cF p * dot3 (N p) (Dxx X p)) := by ring
          _ = (dot3 (N p) (Dxx X p)) ^ 2 * aF p ^ 2 +
              dot3 (N p) (Dxx X p) * bF p *
                (2 * aF p * dot3 (N p) (Dxy X p) + bF p * dot3 (N p) (Dyy X p)) := by rw [hsf]
          _ = _ := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hK.le (sq_nonneg _))
    have habc_nn : 0 ≤ aF p ^ 2 + bF p * cF p := nonneg_of_mul_nonneg_right hquad hLsq
    exact mul_nonneg habc_nn hN2.le
  -- Write `-Φ = ∂_x(w₀ ∂_y w₁) - ∂_y(w₀ ∂_x w₁)` and integrate over `[-2, 2]²`!
  let G1 : R 2 → ℝ := fun p => W p 0 * Dy W p 1
  let G2 : R 2 → ℝ := fun p => W p 0 * Dx W p 1
  have hΦ_div (p : R 2) (hp : p ∈ O) :
      Φ p = fderiv ℝ G2 p (basisVector 1) - fderiv ℝ G1 p (basisVector 0) := by
    have hWcd := hW_cd_O p hp
    have hW0_d : DifferentiableAt ℝ (fun q => W q 0) p :=
      ((contDiff_apply ℝ _ 0).contDiffAt.comp p hWcd).differentiableAt (by simp)
    have hDyW1_d : DifferentiableAt ℝ (fun q => Dy W q 1) p :=
      ((contDiff_apply ℝ _ 1).contDiffAt.comp p (contDiffAt_Dy hWcd)).differentiableAt (by simp)
    have hDxW1_d : DifferentiableAt ℝ (fun q => Dx W q 1) p :=
      ((contDiff_apply ℝ _ 1).contDiffAt.comp p (contDiffAt_Dx hWcd)).differentiableAt (by simp)
    have hG1 : fderiv ℝ G1 p (basisVector 0) =
        Dx W p 0 * Dy W p 1 + W p 0 * Dyx W p 1 := by
      have hmul := hW0_d.hasFDerivAt.mul hDyW1_d.hasFDerivAt
      have hv := congrArg (fun L => L (basisVector 0)) hmul.fderiv
      change fderiv ℝ G1 p (basisVector 0) =
        W p 0 * fderiv ℝ (fun q => Dy W q 1) p (basisVector 0) +
        Dy W p 1 * fderiv ℝ (fun q => W q 0) p (basisVector 0) at hv
      rw [fderiv_comp_eval (hWcd.differentiableAt (by simp)) (basisVector 0) 0,
        fderiv_comp_eval ((contDiffAt_Dy hWcd).differentiableAt (by simp)) (basisVector 0) 1] at hv
      rw [hv]; dsimp only [Dx, Dy, Dyx]; ring
    have hG2 : fderiv ℝ G2 p (basisVector 1) =
        Dy W p 0 * Dx W p 1 + W p 0 * Dxy W p 1 := by
      have hmul := hW0_d.hasFDerivAt.mul hDxW1_d.hasFDerivAt
      have hv := congrArg (fun L => L (basisVector 1)) hmul.fderiv
      change fderiv ℝ G2 p (basisVector 1) =
        W p 0 * fderiv ℝ (fun q => Dx W q 1) p (basisVector 1) +
        Dx W p 1 * fderiv ℝ (fun q => W q 0) p (basisVector 1) at hv
      rw [fderiv_comp_eval (hWcd.differentiableAt (by simp)) (basisVector 1) 0,
        fderiv_comp_eval ((contDiffAt_Dx hWcd).differentiableAt (by simp)) (basisVector 1) 1] at hv
      rw [hv]; dsimp only [Dx, Dy, Dxy]; ring
    have hsym : Dxy W p 1 = Dyx W p 1 := congrFun (Dxy_eq_Dyx hWcd) 1
    rw [hG1, hG2, hsym]
    simp [Φ, cross3]; ring
  -- Continuity of `Φ`, `∂_x G1`, `∂_y G2` on `[-2, 2]²` (open `O` contains `[-2, 2]²`).
  have hbox_mem (x y : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (hy : y ∈ Icc (-2 : ℝ) 2) :
      (![x, y] : R 2) ∈ closedBall (0 : R 2) 2 := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    fin_cases i
    · simpa [Real.norm_eq_abs, abs_le] using hx
    · simpa [Real.norm_eq_abs, abs_le] using hy
  have hΦ_contOn : ContinuousOn Φ (closedBall (0 : R 2) 2) := fun p hp => by
    have h1 := (contDiffAt_cross3 (contDiffAt_Dx (hW_cd p hp)) (contDiffAt_Dy (hW_cd p hp))).continuousAt
    exact (((continuous_apply 2).continuousAt.comp h1).neg).continuousWithinAt
  have hG1_dx_contOn : ContinuousOn (fun p => fderiv ℝ G1 p (basisVector 0)) (closedBall (0 : R 2) 2) := fun p hp => by
    have hcd : ContDiffAt ℝ ∞ G1 p :=
      ((contDiff_apply ℝ _ 0).contDiffAt.comp p (hW_cd p hp)).mul
        ((contDiff_apply ℝ _ 1).contDiffAt.comp p (contDiffAt_Dy (hW_cd p hp)))
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVector 0)).continuous.continuousAt.comp
      (hcd.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt).continuousWithinAt
  have hG2_dy_contOn : ContinuousOn (fun p => fderiv ℝ G2 p (basisVector 1)) (closedBall (0 : R 2) 2) := fun p hp => by
    have hcd : ContDiffAt ℝ ∞ G2 p :=
      ((contDiff_apply ℝ _ 0).contDiffAt.comp p (hW_cd p hp)).mul
        ((contDiff_apply ℝ _ 1).contDiffAt.comp p (contDiffAt_Dx (hW_cd p hp)))
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVector 1)).continuous.continuousAt.comp
      (hcd.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt).continuousWithinAt
  -- Helper: slice derivative `HasDerivAt (fun x => f ![x, y]) (fderiv ℝ f ![x, y] (basisVector 0)) x`!
  have hslice_x (f : R 2 → ℝ) (x y : ℝ) (hf : DifferentiableAt ℝ f ![x, y]) :
      HasDerivAt (fun s => f ![s, y]) (fderiv ℝ f ![x, y] (basisVector 0)) x :=
    hf.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pair_x x y)
  have hslice_y (f : R 2 → ℝ) (x y : ℝ) (hf : DifferentiableAt ℝ f ![x, y]) :
      HasDerivAt (fun t => f ![x, t]) (fderiv ℝ f ![x, y] (basisVector 1)) y :=
    hf.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pair_y x y)
  -- Double integral of `Φ` over `[-2, 2]²` is `0`!
  have hint_Φ_zero : ∫ y in (-2 : ℝ)..2, ∫ x in (-2 : ℝ)..2, Φ ![x, y] = 0 := by
    have hmk_cont : Continuous (fun q : ℝ × ℝ => (![q.1, q.2] : R 2)) :=
      continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
    have hG1_int_x (y : ℝ) (hy : y ∈ Icc (-2 : ℝ) 2) :
        ∫ x in (-2 : ℝ)..2, fderiv ℝ G1 ![x, y] (basisVector 0) = 0 := by
      have hhas : ∀ x ∈ uIcc (-2 : ℝ) 2,
          HasDerivAt (fun s => G1 ![s, y]) (fderiv ℝ G1 ![x, y] (basisVector 0)) x := fun x hx => by
        rw [uIcc_of_le (by norm_num)] at hx
        have hp := hbox_mem x y hx hy
        have hcd : ContDiffAt ℝ ∞ G1 ![x, y] :=
          ((contDiff_apply ℝ _ 0).contDiffAt.comp ![x, y] (hW_cd ![x, y] hp)).mul
            ((contDiff_apply ℝ _ 1).contDiffAt.comp ![x, y] (contDiffAt_Dy (hW_cd ![x, y] hp)))
        exact hslice_x G1 x y (hcd.differentiableAt (by simp))
      have hc : ContinuousOn (fun x => fderiv ℝ G1 ![x, y] (basisVector 0)) (Icc (-2) 2) :=
        hG1_dx_contOn.comp (hmk_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => hbox_mem x y hx hy)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
        (hc.intervalIntegrable_of_Icc (by norm_num))]
      have hw2 : W ![2, y] = 0 := hW_supp ![2, y] (by
        rw [mem_closedBall_zero_iff, not_le]
        have h0 := norm_le_pi_norm (![2, y] : R 2) 0
        simp only [Matrix.cons_val_zero, Real.norm_eq_abs] at h0; linarith [abs_of_pos (show (0 : ℝ) < 2 by norm_num)])
      have hwm2 : W ![-2, y] = 0 := hW_supp ![-2, y] (by
        rw [mem_closedBall_zero_iff, not_le]
        have h0 := norm_le_pi_norm (![-2, y] : R 2) 0
        simp only [Matrix.cons_val_zero, Real.norm_eq_abs] at h0; norm_num at h0; linarith)
      simp [G1, hw2, hwm2]
    have hG2_int_y (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) :
        ∫ y in (-2 : ℝ)..2, fderiv ℝ G2 ![x, y] (basisVector 1) = 0 := by
      have hhas : ∀ y ∈ uIcc (-2 : ℝ) 2,
          HasDerivAt (fun t => G2 ![x, t]) (fderiv ℝ G2 ![x, y] (basisVector 1)) y := fun y hy => by
        rw [uIcc_of_le (by norm_num)] at hy
        have hp := hbox_mem x y hx hy
        have hcd : ContDiffAt ℝ ∞ G2 ![x, y] :=
          ((contDiff_apply ℝ _ 0).contDiffAt.comp ![x, y] (hW_cd ![x, y] hp)).mul
            ((contDiff_apply ℝ _ 1).contDiffAt.comp ![x, y] (contDiffAt_Dx (hW_cd ![x, y] hp)))
        exact hslice_y G2 x y (hcd.differentiableAt (by simp))
      have hc : ContinuousOn (fun y => fderiv ℝ G2 ![x, y] (basisVector 1)) (Icc (-2) 2) :=
        hG2_dy_contOn.comp (hmk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun y hy => hbox_mem x y hx hy)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
        (hc.intervalIntegrable_of_Icc (by norm_num))]
      have hw2 : W ![x, 2] = 0 := hW_supp ![x, 2] (by
        rw [mem_closedBall_zero_iff, not_le]
        have h1 := norm_le_pi_norm (![x, 2] : R 2) 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] at h1; norm_num at h1; linarith)
      have hwm2 : W ![x, -2] = 0 := hW_supp ![x, -2] (by
        rw [mem_closedBall_zero_iff, not_le]
        have h1 := norm_le_pi_norm (![x, -2] : R 2) 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] at h1; norm_num at h1; linarith)
      simp [G2, hw2, hwm2]
    -- Split `∫ y, ∫ x, Φ = ∫ y, ∫ x, ∂_y G2 - ∫ y, ∫ x, ∂_x G1` and swap `∂_y G2` via Fubini!
    have hinner_eq (y : ℝ) (hy : y ∈ Icc (-2 : ℝ) 2) :
        ∫ x in (-2 : ℝ)..2, Φ ![x, y] =
          ∫ x in (-2 : ℝ)..2, fderiv ℝ G2 ![x, y] (basisVector 1) := by
      have hc1 : ContinuousOn (fun x => fderiv ℝ G1 ![x, y] (basisVector 0)) (Icc (-2) 2) :=
        hG1_dx_contOn.comp (hmk_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => hbox_mem x y hx hy)
      have hc2 : ContinuousOn (fun x => fderiv ℝ G2 ![x, y] (basisVector 1)) (Icc (-2) 2) :=
        hG2_dy_contOn.comp (hmk_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => hbox_mem x y hx hy)
      have hcongr : ∫ x in (-2 : ℝ)..2, Φ ![x, y] =
          ∫ x in (-2 : ℝ)..2, (fderiv ℝ G2 ![x, y] (basisVector 1) -
            fderiv ℝ G1 ![x, y] (basisVector 0)) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le (by norm_num)] at hx
          exact hΦ_div ![x, y] (hball_sub_O (hbox_mem x y hx hy))
      rw [hcongr, intervalIntegral.integral_sub (hc2.intervalIntegrable_of_Icc (by norm_num))
        (hc1.intervalIntegrable_of_Icc (by norm_num)), hG1_int_x y hy, sub_zero]
    have hcongr_y : ∫ y in (-2 : ℝ)..2, ∫ x in (-2 : ℝ)..2, Φ ![x, y] =
        ∫ y in (-2 : ℝ)..2, ∫ x in (-2 : ℝ)..2, fderiv ℝ G2 ![x, y] (basisVector 1) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le (by norm_num)] at hy; exact hinner_eq y hy
    rw [hcongr_y]
    -- Convert to `Ioc` integrals and apply Fubini (`MeasureTheory.integral_integral_swap`)!
    simp only [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hprod_int : Integrable (Function.uncurry fun (y x : ℝ) => fderiv ℝ G2 ![x, y] (basisVector 1))
        ((volume.restrict (Ioc (-2 : ℝ) 2)).prod (volume.restrict (Ioc (-2 : ℝ) 2))) := by
      rw [Measure.prod_restrict]
      have hcont_prod : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ G2 ![q.2, q.1] (basisVector 1))
          (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
        hG2_dy_contOn.comp (continuous_pi fun i => by fin_cases i; exact continuous_snd; exact continuous_fst).continuousOn
          (fun q hq => hbox_mem q.2 q.1 hq.2 hq.1)
      exact (hcont_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have h := hG2_int_y x (Ioc_subset_Icc_self hx)
    rwa [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at h
  -- Since `Φ ≥ 0` and continuous on `[-2, 2]²` with double integral `0`, `Φ ≡ 0` on `[-2, 2]²`!
  have h1d_zero (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc (-2) 2))
      (hf_nn : ∀ t ∈ Icc (-2 : ℝ) 2, 0 ≤ f t) (hf_int : ∫ t in (-2 : ℝ)..2, f t = 0) :
      ∀ t ∈ Icc (-2 : ℝ) 2, f t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < f t := lt_of_le_of_ne (hf_nn t ht) (Ne.symm hne)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousOn_iff.mp hf_cont t ht (f t / 2) (half_pos hpos)
    let a0 : ℝ := max (-2) (t - δ / 2)
    let b0 : ℝ := min 2 (t + δ / 2)
    have ha0_lt_b0 : a0 < b0 := by
      dsimp only [a0, b0]
      rcases ht with ⟨ht1, ht2⟩
      simp only [max_lt_iff, lt_min_iff]
      refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub1 : Icc (-2) a0 ⊆ Icc (-2) 2 := fun s hs => ⟨hs.1, hs.2.trans (ha0_lt_b0.le.trans (min_le_left _ _))⟩
    have hsub2 : Icc a0 b0 ⊆ Icc (-2) 2 := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
    have hsub12 : Icc (-2) b0 ⊆ Icc (-2) 2 := fun s hs => ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have hsub3 : Icc b0 2 ⊆ Icc (-2) 2 := fun s hs => ⟨(le_max_left (-2 : ℝ) _).trans (ha0_lt_b0.le.trans hs.1), hs.2⟩
    have hgt : ∀ s ∈ Icc a0 b0, f t / 2 ≤ f s := fun s hs => by
      have hd : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
        have h2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
        constructor <;> linarith
      have hfd := hδ_prop s (hsub2 hs) hd
      rw [Real.dist_eq, abs_lt] at hfd
      linarith
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono hsub1).intervalIntegrable_of_Icc (μ := volume) (le_max_left _ _))
      ((hf_cont.mono hsub2).intervalIntegrable_of_Icc (μ := volume) ha0_lt_b0.le)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono hsub12).intervalIntegrable_of_Icc (μ := volume) ((le_max_left (-2 : ℝ) _).trans ha0_lt_b0.le))
      ((hf_cont.mono hsub3).intervalIntegrable_of_Icc (μ := volume) (min_le_left _ _))
    have hnn1 : 0 ≤ ∫ s in (-2 : ℝ)..a0, f s :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun s hs => hf_nn s (hsub1 hs)
    have hnn3 : 0 ≤ ∫ s in b0..2, f s :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun s hs => hf_nn s (hsub3 hs)
    have hmid : 0 < ∫ s in a0..b0, f s := by
      have hle : ∫ _ in a0..b0, (f t / 2) ≤ ∫ s in a0..b0, f s :=
        intervalIntegral.integral_mono_on ha0_lt_b0.le intervalIntegrable_const
          ((hf_cont.mono hsub2).intervalIntegrable_of_Icc ha0_lt_b0.le) hgt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have : 0 < (b0 - a0) * (f t / 2) := mul_pos (sub_pos.mpr ha0_lt_b0) (half_pos hpos)
      linarith
    linarith
  have hslice_cont : ContinuousOn (fun y => ∫ x in (-2 : ℝ)..2, Φ ![x, y]) (Icc (-2) 2) := by
    have huc : UniformContinuousOn (fun q : ℝ × ℝ => Φ ![q.1, q.2]) (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (hΦ_contOn.comp (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd).continuousOn
          (fun q hq => hbox_mem q.1 q.2 hq.1 hq.2))
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hbd⟩ := huc (ε / 5) (by positivity)
    refine ⟨δ, hδ, fun y' hy' hdist => ?_⟩
    rw [Real.dist_eq]
    have hci (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) 2) : ContinuousOn (fun x => Φ ![x, t]) (Icc (-2) 2) :=
      hΦ_contOn.comp (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const).continuousOn
        (fun x hx => hbox_mem x t hx ht)
    rw [← intervalIntegral.integral_sub ((hci y' hy').intervalIntegrable_of_Icc (by norm_num))
      ((hci y hy).intervalIntegrable_of_Icc (by norm_num))]
    have hbd_fn : ∀ x ∈ uIoc (-2 : ℝ) 2, ‖Φ ![x, y'] - Φ ![x, y]‖ ≤ ε / 5 := fun x hx => by
      rw [uIoc_of_le (by norm_num)] at hx
      have hx' := Ioc_subset_Icc_self hx
      have hd : dist (x, y') (x, y) < δ := by simpa [Prod.dist_eq, hδ] using hdist
      simpa [Real.dist_eq, Real.norm_eq_abs] using (hbd (x, y') ⟨hx', hy'⟩ (x, y) ⟨hx', hy⟩ hd).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_fn
    rw [Real.norm_eq_abs] at hnorm
    have hlen : |(2 : ℝ) - (-2)| = 4 := by norm_num
    rw [hlen] at hnorm
    linarith
  have hΦ_zero_box (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) : Φ p = 0 := by
    have hpx : p 0 ∈ Icc (-2 : ℝ) 2 := by
      rw [mem_closedBall_zero_iff] at hp
      exact abs_le.mp ((Real.norm_eq_abs _ ▸ norm_le_pi_norm p 0).trans hp)
    have hpy : p 1 ∈ Icc (-2 : ℝ) 2 := by
      rw [mem_closedBall_zero_iff] at hp
      exact abs_le.mp ((Real.norm_eq_abs _ ▸ norm_le_pi_norm p 1).trans hp)
    have hpeq : ![p 0, p 1] = p := funext fun i => by fin_cases i <;> rfl
    have hy_int0 : ∫ x in (-2 : ℝ)..2, Φ ![x, p 1] = 0 :=
      h1d_zero (fun y => ∫ x in (-2 : ℝ)..2, Φ ![x, y]) hslice_cont
        (fun y hy => intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
          hΦ_nn ![x, y] (hbox_mem x y hx hy))
        hint_Φ_zero (p 1) hpy
    have hx_cont : ContinuousOn (fun x => Φ ![x, p 1]) (Icc (-2) 2) :=
      hΦ_contOn.comp (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const).continuousOn
        (fun x hx => hbox_mem x (p 1) hx hpy)
    have h0 := h1d_zero (fun x => Φ ![x, p 1]) hx_cont
      (fun x hx => hΦ_nn ![x, p 1] (hbox_mem x (p 1) hx hpy)) hy_int0 (p 0) hpx
    rwa [hpeq] at h0
  -- Hence `a = b = c = 0` on `closedBall 0 2`, so `Dx W = Dy W = 0`, so `W ≡ 0`, so `Dx V = Dy V = 0`, so `V ≡ 0`!
  have hW_fderiv_zero (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) : fderiv ℝ W p = 0 := by
    have hΦ0 := hΦ_zero_box p hp
    rw [hΦ_eq p (hball_sub_O hp)] at hΦ0
    have habc0 : aF p ^ 2 + bF p * cF p = 0 :=
      (mul_eq_zero.mp hΦ0).resolve_right (ne_of_gt (hN2_pos p hp))
    have hL := hL_pos p hp
    have hK := hK_pos p hp
    have hsf := hsecond_form p (hball_sub_O hp)
    have hquad0 : (dot3 (N p) (Dxx X p) * aF p + dot3 (N p) (Dxy X p) * bF p) ^ 2 +
        (dot3 (N p) (Dxx X p) * dot3 (N p) (Dyy X p) - (dot3 (N p) (Dxy X p)) ^ 2) * bF p ^ 2 = 0 := by
      have hid : (dot3 (N p) (Dxx X p)) ^ 2 * (aF p ^ 2 + bF p * cF p) =
          (dot3 (N p) (Dxx X p) * aF p + dot3 (N p) (Dxy X p) * bF p) ^ 2 +
          (dot3 (N p) (Dxx X p) * dot3 (N p) (Dyy X p) - (dot3 (N p) (Dxy X p)) ^ 2) * bF p ^ 2 := by
        calc (dot3 (N p) (Dxx X p)) ^ 2 * (aF p ^ 2 + bF p * cF p)
            = (dot3 (N p) (Dxx X p)) ^ 2 * aF p ^ 2 +
              dot3 (N p) (Dxx X p) * bF p * (cF p * dot3 (N p) (Dxx X p)) := by ring
          _ = (dot3 (N p) (Dxx X p)) ^ 2 * aF p ^ 2 +
              dot3 (N p) (Dxx X p) * bF p *
                (2 * aF p * dot3 (N p) (Dxy X p) + bF p * dot3 (N p) (Dyy X p)) := by rw [hsf]
          _ = _ := by ring
      rw [← hid, habc0, mul_zero]
    have hb0 : bF p = 0 := by
      have h1 : (dot3 (N p) (Dxx X p) * dot3 (N p) (Dyy X p) - (dot3 (N p) (Dxy X p)) ^ 2) * bF p ^ 2 = 0 := by
        nlinarith [sq_nonneg (dot3 (N p) (Dxx X p) * aF p + dot3 (N p) (Dxy X p) * bF p),
          mul_nonneg hK.le (sq_nonneg (bF p))]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (ne_of_gt hK))
    have ha0 : aF p = 0 := by
      rw [hb0, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hquad0
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hquad0)).resolve_left (ne_of_gt hL)
    have hc0 : cF p = 0 := by
      rw [ha0, hb0] at hsf; simp only [mul_zero, zero_mul, add_zero] at hsf
      exact (mul_eq_zero.mp hsf).resolve_right (ne_of_gt hL)
    obtain ⟨hWx_eq, hWy_eq⟩ := hW_expand p (hball_sub_O hp)
    rw [ha0, hb0, zero_smul, zero_smul, add_zero] at hWx_eq
    rw [hc0, ha0, zero_smul, zero_smul, sub_zero] at hWy_eq
    ext v i
    have hv : v = v 0 • basisVector 0 + v 1 • basisVector 1 := by
      funext k; fin_cases k <;> simp [basisVector]
    rw [hv, map_add, map_smul, map_smul]
    change (v 0 • Dx W p + v 1 • Dy W p) i = 0
    rw [hWx_eq, hWy_eq]; simp
  have hmid_in : (![3 / 2, 0] : R 2) ∈ ball (0 : R 2) 2 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i; fin_cases i <;> norm_num
  have hmid_out : (![3 / 2, 0] : R 2) ∉ closedBall (0 : R 2) 1 := by
    rw [mem_closedBall_zero_iff, not_le]
    have h0 := norm_le_pi_norm (![3 / 2, 0] : R 2) 0
    simp only [Matrix.cons_val_zero, Real.norm_eq_abs] at h0; norm_num at h0; linarith
  have hW_zero_ball (p : R 2) (hp : p ∈ ball (0 : R 2) 2) : W p = 0 := by
    have hconst : W p = W ![3 / 2, 0] :=
      (convex_ball (0 : R 2) 2).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun q hq => ((hW_cd q (ball_subset_closedBall hq)).differentiableAt (by simp)).differentiableWithinAt)
        (fun q hq => by
          rw [fderivWithin_of_isOpen isOpen_ball hq]
          exact hW_fderiv_zero q (ball_subset_closedBall hq))
        hp hmid_in
    rw [hconst]; exact hW_supp ![3 / 2, 0] hmid_out
  have hV_fderiv_zero (p : R 2) (hp : p ∈ ball (0 : R 2) 2) : fderiv ℝ V p = 0 := by
    obtain ⟨hc1, hc2⟩ := hW_cross p (ball_subset_closedBall hp)
    rw [hW_zero_ball p hp] at hc1 hc2
    have hDx0 : Dx V p = 0 := by rw [← hc1]; funext i; fin_cases i <;> simp [cross3]
    have hDy0 : Dy V p = 0 := by rw [← hc2]; funext i; fin_cases i <;> simp [cross3]
    ext v i
    have hv : v = v 0 • basisVector 0 + v 1 • basisVector 1 := by
      funext k; fin_cases k <;> simp [basisVector]
    rw [hv, map_add, map_smul, map_smul]
    change (v 0 • Dx V p + v 1 • Dy V p) i = 0
    rw [hDx0, hDy0]; simp
  intro p
  by_cases hp : p ∈ ball (0 : R 2) 2
  · have hconst : V p = V ![3 / 2, 0] :=
      (convex_ball (0 : R 2) 2).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun q _ => (hV.differentiable (by simp) q).differentiableWithinAt)
        (fun q hq => by rw [fderivWithin_of_isOpen isOpen_ball hq]; exact hV_fderiv_zero q hq)
        hp hmid_in
    rw [hconst]; exact hsupp ![3 / 2, 0] hmid_out
  · exact hsupp p fun h1 => hp (closedBall_subset_ball (by norm_num) h1)

/-- The elliptic convex paraboloid `X₊(x, y) = (x, y, (x² + y²) / 2)`. -/
def paraboloid (p : R 2) : R 3 := ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2) / 2]

/-- The hyperbolic saddle `X₋(x, y) = (x, y, x y)`. -/
def saddle (p : R 2) : R 3 := ![p 0, p 1, p 0 * p 1]

private lemma paraboloid_contDiff : ContDiff ℝ ∞ paraboloid := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ _ 0
  · exact contDiff_apply ℝ _ 1
  · exact (((contDiff_apply ℝ _ 0).pow 2).add ((contDiff_apply ℝ _ 1).pow 2)).div_const 2

private lemma paraboloid_fderiv (p v : R 2) :
    fderiv ℝ paraboloid p v = ![v 0, v 1, p 0 * v 0 + p 1 * v 1] := by
  have hhas : HasFDerivAt paraboloid
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => p2 0
        | ⟨1, _⟩ => p2 1
        | ⟨2, _⟩ => p 0 • p2 0 + p 1 • p2 1) p := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (p2 0).hasFDerivAt
    · exact (p2 1).hasFDerivAt
    · have h0 : HasFDerivAt (fun q : R 2 => q 0 ^ 2) ((2 * p 0) • p2 0) p := by
        simpa [mul_comm] using ((p2 0).hasFDerivAt (x := p)).pow 2
      have h1 : HasFDerivAt (fun q : R 2 => q 1 ^ 2) ((2 * p 1) • p2 1) p := by
        simpa [mul_comm] using ((p2 1).hasFDerivAt (x := p)).pow 2
      have hdiv : HasFDerivAt (fun q : R 2 => (q 0 ^ 2 + q 1 ^ 2) / 2)
          ((1 / 2 : ℝ) • ((2 * p 0) • p2 0 + (2 * p 1) • p2 1)) p := by
        have h := (h0.add h1).const_mul (1 / 2 : ℝ)
        have heq : (fun y : R 2 => (1 / 2 : ℝ) * ((fun q : R 2 => q 0 ^ 2) + fun q : R 2 => q 1 ^ 2) y) =
            fun q : R 2 => (q 0 ^ 2 + q 1 ^ 2) / 2 := funext fun q => by simp only [Pi.add_apply]; ring
        rwa [heq] at h
      exact hasFDerivAt_congr_deriv hdiv (by ext w; simp [p2]; ring)
  rw [hhas.fderiv]
  funext i; fin_cases i <;> simp [p2]

theorem paraboloid_immersion : Immersion 2 paraboloid := by
  refine ⟨fun c => by rw [r2_chart_eq c]; exact paraboloid_contDiff.contDiffOn, fun c p _ => ?_⟩
  rw [r2_chart_eq c]
  intro u v huv
  change fderiv ℝ paraboloid p u = fderiv ℝ paraboloid p v at huv
  funext i
  fin_cases i
  · simpa [paraboloid_fderiv] using congrFun huv 0
  · simpa [paraboloid_fderiv] using congrFun huv 1

private lemma paraboloid_partials (p : R 2) :
    Dx paraboloid p = ![1, 0, p 0] ∧ Dy paraboloid p = ![0, 1, p 1] ∧
    Dxx paraboloid p = ![0, 0, 1] ∧ Dxy paraboloid p = ![0, 0, 0] ∧
    Dyy paraboloid p = ![0, 0, 1] := by
  have hDx : Dx paraboloid = fun q => ![1, 0, q 0] := funext fun q => by
    dsimp only [Dx]; rw [paraboloid_fderiv]; funext i; fin_cases i <;> simp [basisVector]
  have hDy : Dy paraboloid = fun q => ![0, 1, q 1] := funext fun q => by
    dsimp only [Dy]; rw [paraboloid_fderiv]; funext i; fin_cases i <;> simp [basisVector]
  have hDx_fd (v : R 2) : fderiv ℝ (Dx paraboloid) p v = ![0, 0, v 0] := by
    rw [hDx]
    have hhas : HasFDerivAt (fun q : R 2 => (![1, 0, q 0] : R 3))
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => (0 : R 2 →L[ℝ] ℝ)
          | ⟨1, _⟩ => 0
          | ⟨2, _⟩ => p2 0) p :=
      hasFDerivAt_pi.mpr fun i => by
        fin_cases i
        · exact hasFDerivAt_const (1 : ℝ) p
        · exact hasFDerivAt_const (0 : ℝ) p
        · exact (p2 0).hasFDerivAt
    rw [hhas.fderiv]; funext i; fin_cases i <;> simp [p2]
  have hDy_fd (v : R 2) : fderiv ℝ (Dy paraboloid) p v = ![0, 0, v 1] := by
    rw [hDy]
    have hhas : HasFDerivAt (fun q : R 2 => (![0, 1, q 1] : R 3))
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => (0 : R 2 →L[ℝ] ℝ)
          | ⟨1, _⟩ => 0
          | ⟨2, _⟩ => p2 1) p :=
      hasFDerivAt_pi.mpr fun i => by
        fin_cases i
        · exact hasFDerivAt_const (0 : ℝ) p
        · exact hasFDerivAt_const (1 : ℝ) p
        · exact (p2 1).hasFDerivAt
    rw [hhas.fderiv]; funext i; fin_cases i <;> simp [p2]
  refine ⟨congrFun hDx p, congrFun hDy p, ?_, ?_, ?_⟩
  · dsimp only [Dxx, Dx]; rw [hDx_fd]; funext i; fin_cases i <;> simp [basisVector]
  · dsimp only [Dxy, Dy]; rw [hDx_fd]; funext i; fin_cases i <;> simp [basisVector]
  · dsimp only [Dyy, Dy]; rw [hDy_fd]; funext i; fin_cases i <;> simp [basisVector]

/-- There exists an explicit `C²`-open Whitney window `w` around `paraboloid` in `C^∞(ℝ², ℝ³)` such
that EVERY smooth map `X` in `w` admits NO nonzero smooth bending supported in `closedBall 0 1`! -/
theorem paraboloid_window_no_compact_bending :
    ∃ w : Window 2 (R 2), ∀ X : R 2 → R 3, SmoothMap 2 X →
      Close w (localMap paraboloid) (localMap X) →
      ∀ V : R 2 → R 3, BendsOn 2 X V univ →
        (∀ p : R 2, p ∉ closedBall (0 : R 2) 1 → V p = 0) →
        ∀ p : R 2, V p = 0 := by
  let w : Window 2 (R 2) := {
    order := 2
    chart := fun _ => std 2
    K := fun i => if i = 0 then closedBall (0 : R 2) 2 else ∅
    compact := fun i => by split_ifs; exact isCompact_closedBall 0 2; exact isCompact_empty
    inside := fun _ _ _ => trivial
    localFinite := fun p => ⟨univ, Filter.univ_mem,
      (Finset.range 1).finite_toSet.subset fun i ⟨_, hi, _⟩ => by
        by_contra h; simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
        have hne : i ≠ 0 := by omega
        simp [hne] at hi⟩
    eps := fun _ => 1 / 100
    pos := fun _ => by norm_num
  }
  refine ⟨w, fun X hX_sm hclose V hV_bend hV_supp => ?_⟩
  have hX : ContDiff ℝ ∞ X := by simpa [localMap, std, contDiffOn_univ] using hX_sm (std 2)
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.mpr fun p => (hV_bend (std 2) p trivial trivial).1
  -- Extract `1/100` bounds on 1st and 2nd partials of `X - paraboloid` on `closedBall 0 2`!
  have hbv_norm (a : Fin 2) : ‖basisVector (n := 2) a‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      simp only [basisVector, Pi.single_apply]; split_ifs <;> norm_num
    · have := norm_le_pi_norm (basisVector (n := 2) a) a
      simpa [basisVector] using this
  have h1_close (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) (a : Fin 2) (k : Fin 3) :
      |fderiv ℝ X p (basisVector a) k - fderiv ℝ paraboloid p (basisVector a) k| < 1 / 100 := by
    have hcl := hclose 0 p (by simp [w, hp])
    change ‖jet 2 paraboloid p - jet 2 X p‖ < 1 / 100 at hcl
    have hlt := (norm_le_pi_norm (jet 2 paraboloid p - jet 2 X p) ⟨1, by omega⟩).trans_lt hcl
    have heq : (jet 2 paraboloid p - jet 2 X p) ⟨1, by omega⟩ =
        iteratedFDeriv ℝ 1 (paraboloid - X) p := by
      rw [Pi.sub_apply]; dsimp only [jet]
      exact (iteratedFDeriv_sub_apply (paraboloid_contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hX.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).symm
    rw [heq] at hlt
    have hle1 : ‖iteratedFDeriv ℝ 1 (paraboloid - X) p (fun _ => basisVector a)‖ ≤
        ‖iteratedFDeriv ℝ 1 (paraboloid - X) p‖ := by
      simpa [hbv_norm] using ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 1 (paraboloid - X) p) (fun _ => basisVector a)
    have hle2 : |fderiv ℝ (paraboloid - X) p (basisVector a) k| ≤
        ‖iteratedFDeriv ℝ 1 (paraboloid - X) p (fun _ => basisVector a)‖ := by
      rw [iteratedFDeriv_one_apply]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ (paraboloid - X) p (basisVector a)) k
    have hsub : fderiv ℝ (paraboloid - X) p (basisVector a) k =
        fderiv ℝ paraboloid p (basisVector a) k - fderiv ℝ X p (basisVector a) k := by
      have hfd := ((paraboloid_contDiff.differentiable (by simp) p).hasFDerivAt.sub
        (hX.differentiable (by simp) p).hasFDerivAt).fderiv
      rw [hfd]; rfl
    rw [hsub, abs_sub_comm] at hle2
    exact (hle2.trans hle1).trans_lt hlt
  have h2_close (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) (a b : Fin 2) (k : Fin 3) :
      |fderiv ℝ (fun q => fderiv ℝ X q (basisVector a)) p (basisVector b) k -
       fderiv ℝ (fun q => fderiv ℝ paraboloid q (basisVector a)) p (basisVector b) k| < 1 / 100 := by
    have hcl := hclose 0 p (by simp [w, hp])
    change ‖jet 2 paraboloid p - jet 2 X p‖ < 1 / 100 at hcl
    have hlt := (norm_le_pi_norm (jet 2 paraboloid p - jet 2 X p) ⟨2, by omega⟩).trans_lt hcl
    have heq : (jet 2 paraboloid p - jet 2 X p) ⟨2, by omega⟩ =
        iteratedFDeriv ℝ 2 (paraboloid - X) p := by
      rw [Pi.sub_apply]; dsimp only [jet]
      exact (iteratedFDeriv_sub_apply (paraboloid_contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hX.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).symm
    rw [heq] at hlt
    let args : Fin 2 → R 2 := ![basisVector b, basisVector a]
    have hle1 : ‖iteratedFDeriv ℝ 2 (paraboloid - X) p args‖ ≤
        ‖iteratedFDeriv ℝ 2 (paraboloid - X) p‖ := by
      have hprod : ∏ i : Fin 2, ‖args i‖ = 1 := by
        simp [Fin.prod_univ_two, args, hbv_norm]
      simpa [hprod] using ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 (paraboloid - X) p) args
    have h2eq (F : R 2 → R 3) (hF : ContDiff ℝ ∞ F) :
        iteratedFDeriv ℝ 2 F p args = fderiv ℝ (fun q => fderiv ℝ F q (basisVector a)) p (basisVector b) := by
      rw [iteratedFDeriv_two_apply]
      have hfd_d : DifferentiableAt ℝ (fderiv ℝ F) p :=
        (hF.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun q => fderiv ℝ F q (basisVector a))
          ((ContinuousLinearMap.apply ℝ (R 3) (basisVector a)).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
        ((ContinuousLinearMap.apply ℝ (R 3) (basisVector a)).hasFDerivAt).comp p hfd_d.hasFDerivAt
      simpa [args] using (congrArg (fun L => L (basisVector b)) h1.fderiv).symm
    have hsub : fderiv ℝ (fun q => fderiv ℝ (paraboloid - X) q (basisVector a)) p (basisVector b) k =
        fderiv ℝ (fun q => fderiv ℝ paraboloid q (basisVector a)) p (basisVector b) k -
        fderiv ℝ (fun q => fderiv ℝ X q (basisVector a)) p (basisVector b) k := by
      have hfun : (fun q => fderiv ℝ (paraboloid - X) q (basisVector a)) =
          (fun q => fderiv ℝ paraboloid q (basisVector a)) - (fun q => fderiv ℝ X q (basisVector a)) := by
        funext q
        have hfd := ((paraboloid_contDiff.differentiable (by simp) q).hasFDerivAt.sub
          (hX.differentiable (by simp) q).hasFDerivAt).fderiv
        exact congrArg (fun L => L (basisVector a)) hfd
      rw [hfun]
      have hd1 : DifferentiableAt ℝ (fun q => fderiv ℝ paraboloid q (basisVector a)) p :=
        ((ContinuousLinearMap.apply ℝ (R 3) (basisVector a)).hasFDerivAt.comp p
          ((paraboloid_contDiff.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun q => fderiv ℝ X q (basisVector a)) p :=
        ((ContinuousLinearMap.apply ℝ (R 3) (basisVector a)).hasFDerivAt.comp p
          ((hX.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt).differentiableAt
      exact congrFun (congrArg (fun L => L (basisVector b)) (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv) k
    have hle2 : |fderiv ℝ (fun q => fderiv ℝ (paraboloid - X) q (basisVector a)) p (basisVector b) k| ≤
        ‖iteratedFDeriv ℝ 2 (paraboloid - X) p args‖ := by
      rw [h2eq (paraboloid - X) (paraboloid_contDiff.sub hX)]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        (fderiv ℝ (fun q => fderiv ℝ (paraboloid - X) q (basisVector a)) p (basisVector b)) k
    rw [hsub, abs_sub_comm] at hle2
    exact (hle2.trans hle1).trans_lt hlt
  -- Verify positivity of `N 2`, `L`, and `L * N₂ - M²` on `closedBall 0 2`!
  have hpos_all (p : R 2) (hp : p ∈ closedBall (0 : R 2) 2) :
      0 < cross3 (Dx X p) (Dy X p) 2 ∧
      0 < dot3 (cross3 (Dx X p) (Dy X p)) (Dxx X p) ∧
      0 < dot3 (cross3 (Dx X p) (Dy X p)) (Dxx X p) *
            dot3 (cross3 (Dx X p) (Dy X p)) (Dyy X p) -
          (dot3 (cross3 (Dx X p) (Dy X p)) (Dxy X p)) ^ 2 := by
    obtain ⟨hpx, hpy, hpxx, hpxy, hpyy⟩ := paraboloid_partials p
    have hp0 : |p 0| ≤ 2 := by
      rw [mem_closedBall_zero_iff] at hp
      exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm p 0).trans hp
    have hp1 : |p 1| ≤ 2 := by
      rw [mem_closedBall_zero_iff] at hp
      exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm p 1).trans hp
    have hx0 : |Dx X p 0 - 1| < 1 / 100 := by
      have h := h1_close p hp 0 0; change |Dx X p 0 - Dx paraboloid p 0| < 1 / 100 at h; simpa [hpx] using h
    have hx1 : |Dx X p 1| < 1 / 100 := by
      have h := h1_close p hp 0 1; change |Dx X p 1 - Dx paraboloid p 1| < 1 / 100 at h; simpa [hpx] using h
    have hx2 : |Dx X p 2 - p 0| < 1 / 100 := by
      have h := h1_close p hp 0 2; change |Dx X p 2 - Dx paraboloid p 2| < 1 / 100 at h; simpa [hpx] using h
    have hy0 : |Dy X p 0| < 1 / 100 := by
      have h := h1_close p hp 1 0; change |Dy X p 0 - Dy paraboloid p 0| < 1 / 100 at h; simpa [hpy] using h
    have hy1 : |Dy X p 1 - 1| < 1 / 100 := by
      have h := h1_close p hp 1 1; change |Dy X p 1 - Dy paraboloid p 1| < 1 / 100 at h; simpa [hpy] using h
    have hy2 : |Dy X p 2 - p 1| < 1 / 100 := by
      have h := h1_close p hp 1 2; change |Dy X p 2 - Dy paraboloid p 2| < 1 / 100 at h; simpa [hpy] using h
    have hxx0 : |Dxx X p 0| < 1 / 100 := by
      have h := h2_close p hp 0 0 0; change |Dxx X p 0 - Dxx paraboloid p 0| < 1 / 100 at h; simpa [hpxx] using h
    have hxx1 : |Dxx X p 1| < 1 / 100 := by
      have h := h2_close p hp 0 0 1; change |Dxx X p 1 - Dxx paraboloid p 1| < 1 / 100 at h; simpa [hpxx] using h
    have hxx2 : |Dxx X p 2 - 1| < 1 / 100 := by
      have h := h2_close p hp 0 0 2; change |Dxx X p 2 - Dxx paraboloid p 2| < 1 / 100 at h; simpa [hpxx] using h
    have hxy0 : |Dxy X p 0| < 1 / 100 := by
      have h := h2_close p hp 0 1 0; change |Dxy X p 0 - Dxy paraboloid p 0| < 1 / 100 at h; simpa [hpxy] using h
    have hxy1 : |Dxy X p 1| < 1 / 100 := by
      have h := h2_close p hp 0 1 1; change |Dxy X p 1 - Dxy paraboloid p 1| < 1 / 100 at h; simpa [hpxy] using h
    have hxy2 : |Dxy X p 2| < 1 / 100 := by
      have h := h2_close p hp 0 1 2; change |Dxy X p 2 - Dxy paraboloid p 2| < 1 / 100 at h; simpa [hpxy] using h
    have hyy0 : |Dyy X p 0| < 1 / 100 := by
      have h := h2_close p hp 1 1 0; change |Dyy X p 0 - Dyy paraboloid p 0| < 1 / 100 at h; simpa [hpyy] using h
    have hyy1 : |Dyy X p 1| < 1 / 100 := by
      have h := h2_close p hp 1 1 1; change |Dyy X p 1 - Dyy paraboloid p 1| < 1 / 100 at h; simpa [hpyy] using h
    have hyy2 : |Dyy X p 2 - 1| < 1 / 100 := by
      have h := h2_close p hp 1 1 2; change |Dyy X p 2 - Dyy paraboloid p 2| < 1 / 100 at h; simpa [hpyy] using h
    have hx0' := abs_lt.mp hx0; have hx1' := abs_lt.mp hx1; have hx2' := abs_lt.mp hx2
    have hy0' := abs_lt.mp hy0; have hy1' := abs_lt.mp hy1; have hy2' := abs_lt.mp hy2
    have hxx0' := abs_lt.mp hxx0; have hxx1' := abs_lt.mp hxx1; have hxx2' := abs_lt.mp hxx2
    have hxy0' := abs_lt.mp hxy0; have hxy1' := abs_lt.mp hxy1; have hxy2' := abs_lt.mp hxy2
    have hyy0' := abs_lt.mp hyy0; have hyy1' := abs_lt.mp hyy1; have hyy2' := abs_lt.mp hyy2
    have hp0' := abs_le.mp hp0; have hp1' := abs_le.mp hp1
    have hN0_bd : |cross3 (Dx X p) (Dy X p) 0| ≤ 3 := by
      simp [cross3]; rw [abs_le]; constructor <;> nlinarith
    have hN1_bd : |cross3 (Dx X p) (Dy X p) 1| ≤ 3 := by
      simp [cross3]; rw [abs_le]; constructor <;> nlinarith
    have hN2_lo : (9 : ℝ) / 10 < cross3 (Dx X p) (Dy X p) 2 := by
      simp [cross3]; nlinarith
    have hN2_hi : cross3 (Dx X p) (Dy X p) 2 < 11 / 10 := by
      simp [cross3]; nlinarith
    have hN0' := abs_le.mp hN0_bd
    have hN1' := abs_le.mp hN1_bd
    have hL_lo : (4 : ℝ) / 5 < dot3 (cross3 (Dx X p) (Dy X p)) (Dxx X p) := by
      dsimp only [dot3]; nlinarith
    have hN2f_lo : (4 : ℝ) / 5 < dot3 (cross3 (Dx X p) (Dy X p)) (Dyy X p) := by
      dsimp only [dot3]; nlinarith
    have hM_bd : |dot3 (cross3 (Dx X p) (Dy X p)) (Dxy X p)| < 1 / 5 := by
      dsimp only [dot3]; rw [abs_lt]; constructor <;> nlinarith
    have hM' := abs_lt.mp hM_bd
    exact ⟨by linarith, by linarith, by nlinarith⟩
  exact darboux_convex_bending_zero hX hV (fun p => (hV_bend (std 2) p trivial trivial).2) hV_supp
    (fun p hp => (hpos_all p hp).1) (fun p hp => (hpos_all p hp).2.1) (fun p hp => (hpos_all p hp).2.2)

/-- **DISPROOF of `Typically 2 (Abundant 2)` at the critical dimension `(2, 3)`**. -/
theorem not_typically_abundant_two_three :
    ¬ Typically 2 (Abundant (M := R 2) (q := 3) 2) := by
  rintro ⟨U, hU, hAb⟩
  obtain ⟨w, hw⟩ := paraboloid_window_no_compact_bending
  obtain ⟨X, hXU, hcl⟩ := hU.2.2 paraboloid paraboloid_immersion w
  have hX_sm : SmoothMap 2 X := (hU.1 X hXU).1
  let p0 : Curved.domain X (std 2) (std 3) := ⟨0, trivial, trivial⟩
  have h0_int : (std 2).val.symm p0.val ∈ interior (closedBall (0 : R 2) 1) := by
    rw [mem_interior_iff_mem_nhds]
    exact closedBall_mem_nhds 0 one_pos
  obtain ⟨k, hk⟩ := hAb X hXU (std 2) p0 (closedBall 0 1) isClosed_closedBall h0_int
  have hbot : space (identityMetric 3) (closedBall 0 1) p0 k = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro v ⟨V, hv, hz, rfl⟩
    have hV0 : V (std 3) = 0 := funext fun q =>
      hw X hX_sm hcl (V (std 3)) (bends_iff.mp hv) (fun r hr => hz (std 3) r hr trivial) q
    have hd' : IsOpen (Curved.domain X (std 2) (std 3)) := by
      have e : Curved.domain X (std 2) (std 3) = univ := Set.ext fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
      rw [e]; exact isOpen_univ
    have hY : OnPatch (Curved.domain X (std 2) (std 3)) (V (std 3) ∘ (std 2).val.symm) := by
      rw [hV0]; exact fun _ => contDiffAt_const
    have he' := (read_hol hd' p0 hY).zero (fun x r => by rw [read_val hd' p0 hY, hV0]; rfl) p0
    change cut k (readField p0 (V (std 3) ∘ (std 2).val.symm) p0) = 0
    rw [he', map_zero]
  change 0 < Module.finrank ℝ (space (identityMetric 3) (closedBall 0 1) p0 k) at hk
  rw [hbot] at hk
  simp at hk

/-- **DISPROOF of `Typically 2 (Extends 2)` at the critical dimension `(2, 3)`**. -/
theorem not_typically_extends_two_three :
    ¬ Typically 2 (Extends (M := R 2) (q := 3) 2) := by
  rintro ⟨U, hU, hExt⟩
  obtain ⟨w, hw⟩ := paraboloid_window_no_compact_bending
  obtain ⟨X, hXU, hcl⟩ := hU.2.2 paraboloid paraboloid_immersion w
  have hX_sm : SmoothMap 2 X := (hU.1 X hXU).1
  obtain ⟨W, D, _, h0W, _, _, hDsub, H⟩ :=
    hExt X hXU (ball 0 1) isOpen_ball {0} isCompact_singleton (by simp [mem_ball_self one_pos])
  let V : R 2 → R 3 := fun _ => ![1, 0, 0]
  have hV_bend : BendsOn 2 X V (ball 0 1) := by
    intro c x _ _
    rw [r2_chart_eq c]
    refine ⟨contDiffAt_const, ?_⟩
    funext i j
    change ∑ r : Fin 3, (partialMap X (std 2) x i r * (fderiv ℝ V x (basisVector j) r) +
        partialMap X (std 2) x j r * (fderiv ℝ V x (basisVector i) r)) = 0
    simp [V]
  obtain ⟨Z, hZ_bend, hZW, hZout⟩ := H V hV_bend
  have hZ0 : ∀ p, Z p = 0 := hw X hX_sm hcl Z hZ_bend fun p hp =>
    hZout (fun hpD => hp (ball_subset_closedBall (hDsub hpD)))
  have h1 : Z 0 = V 0 := hZW (h0W (mem_singleton 0))
  rw [hZ0 0] at h1
  have h10 := congrFun h1 0
  simp [V] at h10

/-- **DISPROOF of generic `Paths.Germs 2` at the critical dimension `(2, 3)`**. -/
theorem not_generic_paths_germs_two_three :
    ¬ ∃ U : Set (R 2 → R 3), RelativeGeneric 2 U ∧ ∀ X ∈ U, Bendings.Paths.Germs 2 U X := by
  rintro ⟨U, hU, hG⟩
  exact not_typically_extends_two_three ⟨U, hU, fun X hX => (hG X hX).extends⟩

/-- **Elliptic Cauchy–Riemann Unique Continuation**: `paraboloid` satisfies `Vanishes 2 paraboloid`!
Every smooth bending `V = (a, b, c)` of `paraboloid` produces a holomorphic function
`F(x + i y) = (a + x c) + i (b + y c)` on `ℂ`; vanishing on any nonempty open set `Dᶜ` forces
`F ≡ 0` by the complex identity theorem, hence `c = ∂_x(Re F) = 0` and `V ≡ 0`. -/
theorem paraboloid_vanishes : Vanishes 2 paraboloid := by
  intro c p D hD hDne k
  obtain rfl := r2_chart_eq c
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro w ⟨V, hv, hz, rfl⟩
  let Wv : R 2 → R 3 := V (std 3)
  have hbend : BendsOn 2 paraboloid Wv univ := bends_iff.mp hv
  have hWv_cd : ContDiff ℝ ∞ Wv := contDiff_iff_contDiffAt.mpr fun q => (hbend (std 2) q trivial trivial).1
  -- Extract the 3 bending equations for `Wv = (a, b, c)`:
  -- `a_x + x c_x = 0`, `b_y + y c_y = 0`, `a_y + b_x + x c_y + y c_x = 0`.
  have heqs (q : R 2) :
      Dx Wv q 0 + q 0 * Dx Wv q 2 = 0 ∧
      Dy Wv q 1 + q 1 * Dy Wv q 2 = 0 ∧
      Dy Wv q 0 + Dx Wv q 1 + q 0 * Dy Wv q 2 + q 1 * Dx Wv q 2 = 0 := by
    have h00 := congrFun (congrFun (hbend (std 2) q trivial trivial).2 0) 0
    have h11 := congrFun (congrFun (hbend (std 2) q trivial trivial).2 1) 1
    have h01 := congrFun (congrFun (hbend (std 2) q trivial trivial).2 0) 1
    obtain ⟨hpx, hpy, _, _, _⟩ := paraboloid_partials q
    change ∑ r : Fin 3, (Dx paraboloid q r * Dx Wv q r + Dx paraboloid q r * Dx Wv q r) = 0 at h00
    change ∑ r : Fin 3, (Dy paraboloid q r * Dy Wv q r + Dy paraboloid q r * Dy Wv q r) = 0 at h11
    change ∑ r : Fin 3, (Dx paraboloid q r * Dy Wv q r + Dy paraboloid q r * Dx Wv q r) = 0 at h01
    rw [hpx] at h00 h01; rw [hpy] at h11 h01
    simp [Fin.sum_univ_three] at h00 h11 h01
    exact ⟨by linarith, by linarith, by linarith⟩
  -- Define `u(x, y) = a + x c`, `v(x, y) = b + y c` and `F(z) = u(z.re, z.im) + i v(z.re, z.im)`!
  let u : R 2 → ℝ := fun q => Wv q 0 + q 0 * Wv q 2
  let v : R 2 → ℝ := fun q => Wv q 1 + q 1 * Wv q 2
  have hu_fd (q : R 2) :
      HasFDerivAt u (p3 0 ∘L fderiv ℝ Wv q +
        q 0 • (p3 2 ∘L fderiv ℝ Wv q) +
        Wv q 2 • p2 0) q := by
    have h0 := (p3 0).hasFDerivAt.comp q (hWv_cd.differentiable (by simp) q).hasFDerivAt
    have h2 := (p3 2).hasFDerivAt.comp q (hWv_cd.differentiable (by simp) q).hasFDerivAt
    have hmul := (p2 0).hasFDerivAt.mul h2
    exact hasFDerivAt_congr_deriv (h0.add hmul) (by ext w; simp [p2, p3]; ring)
  have hv_fd (q : R 2) :
      HasFDerivAt v (p3 1 ∘L fderiv ℝ Wv q +
        q 1 • (p3 2 ∘L fderiv ℝ Wv q) +
        Wv q 2 • p2 1) q := by
    have h1 := (p3 1).hasFDerivAt.comp q (hWv_cd.differentiable (by simp) q).hasFDerivAt
    have h2 := (p3 2).hasFDerivAt.comp q (hWv_cd.differentiable (by simp) q).hasFDerivAt
    have hmul := (p2 1).hasFDerivAt.mul h2
    exact hasFDerivAt_congr_deriv (h1.add hmul) (by ext w; simp [p2, p3]; ring)
  -- Cauchy–Riemann equations: `u_x = c`, `v_y = c`, `u_y = -v_x`!
  have hCR (q : R 2) :
      fderiv ℝ u q (basisVector 0) = Wv q 2 ∧
      fderiv ℝ v q (basisVector 1) = Wv q 2 ∧
      fderiv ℝ u q (basisVector 1) = -fderiv ℝ v q (basisVector 0) := by
    obtain ⟨h1, h2, h3⟩ := heqs q
    rw [(hu_fd q).fderiv, (hv_fd q).fderiv]
    change Dx Wv q 0 + q 0 * Dx Wv q 2 + Wv q 2 * 1 = Wv q 2 ∧
      Dy Wv q 1 + q 1 * Dy Wv q 2 + Wv q 2 * 1 = Wv q 2 ∧
      Dy Wv q 0 + q 0 * Dy Wv q 2 + Wv q 2 * 0 = -(Dx Wv q 1 + q 1 * Dx Wv q 2 + Wv q 2 * 0)
    exact ⟨by linarith, by linarith, by linarith⟩
  -- `F : ℂ → ℂ` is complex-differentiable everywhere!
  let toR2 : ℂ →L[ℝ] R 2 := ContinuousLinearMap.pi fun i => if i = 0 then Complex.reCLM else Complex.imCLM
  have htoR2 (z : ℂ) : toR2 z = ![z.re, z.im] := funext fun i => by fin_cases i <;> simp [toR2]
  let F : ℂ → ℂ := fun z => ⟨u (toR2 z), v (toR2 z)⟩
  have hF_diff : Differentiable ℂ F := by
    intro z
    let q := toR2 z
    obtain ⟨hux, hvy, huy⟩ := hCR q
    let w_deriv : ℂ := ⟨Wv q 2, fderiv ℝ v q (basisVector 0)⟩
    have hRe_fd : HasFDerivAt (fun ζ => u (toR2 ζ)) ((fderiv ℝ u q).comp toR2) z := by
      rw [(hu_fd q).fderiv]; exact (hu_fd q).comp z toR2.hasFDerivAt
    have hIm_fd : HasFDerivAt (fun ζ => v (toR2 ζ)) ((fderiv ℝ v q).comp toR2) z := by
      rw [(hv_fd q).fderiv]; exact (hv_fd q).comp z toR2.hasFDerivAt
    have hF_real : HasFDerivAt F
        (Complex.ofRealCLM.comp ((fderiv ℝ u q).comp toR2) +
          (Complex.I • Complex.ofRealCLM).comp ((fderiv ℝ v q).comp toR2)) z := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp z hRe_fd
      have h2 := (Complex.I • Complex.ofRealCLM).hasFDerivAt.comp z hIm_fd
      have hsum := h1.add h2
      have hfun : (Complex.ofRealCLM ∘ fun ζ => u (toR2 ζ)) +
          ((Complex.I • Complex.ofRealCLM) ∘ fun ζ => v (toR2 ζ)) = F := by
        funext ζ; apply Complex.ext <;> simp [F]
      rwa [hfun] at hsum
    have hL_eq (h : ℂ) :
        (Complex.ofRealCLM.comp ((fderiv ℝ u q).comp toR2) +
          (Complex.I • Complex.ofRealCLM).comp ((fderiv ℝ v q).comp toR2)) h = w_deriv * h := by
      have hto : toR2 h = h.re • basisVector 0 + h.im • basisVector 1 := by
        funext i; fin_cases i <;> simp [htoR2, basisVector]
      have hu_val : fderiv ℝ u q (toR2 h) = Wv q 2 * h.re - fderiv ℝ v q (basisVector 0) * h.im := by
        rw [hto, map_add, map_smul, map_smul, hux, huy, smul_eq_mul, smul_eq_mul]; ring
      have hv_val : fderiv ℝ v q (toR2 h) = fderiv ℝ v q (basisVector 0) * h.re + Wv q 2 * h.im := by
        rw [hto, map_add, map_smul, map_smul, hvy, smul_eq_mul, smul_eq_mul]; ring
      apply Complex.ext
      · simp [w_deriv, hu_val, hv_val]
      · simp [w_deriv, hu_val, hv_val]; ring
    have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hF_real
    have hlo' : (fun h : ℂ => F (z + h) - F z - h • w_deriv) =o[𝓝 0] (fun h => h) := by
      have heq : (fun h : ℂ => F (z + h) - F z - h • w_deriv) =
          fun h : ℂ => F (z + h) - F z -
            (Complex.ofRealCLM.comp ((fderiv ℝ u q).comp toR2) +
              (Complex.I • Complex.ofRealCLM).comp ((fderiv ℝ v q).comp toR2)) h :=
        funext fun h => by rw [smul_eq_mul, mul_comm, hL_eq h]
      rw [heq]; exact hlo
    exact (hasDerivAt_iff_isLittleO_nhds_zero.mpr hlo').differentiableAt
  -- `F` vanishes on the nonempty open set `toR2 ⁻¹' Dᶜ`, hence `F ≡ 0` on ALL of `ℂ`!
  obtain ⟨y₀, hy₀⟩ := hDne
  let z₀ : ℂ := ⟨y₀ 0, y₀ 1⟩
  have hz₀_in : toR2 z₀ ∈ Dᶜ := by
    have : toR2 z₀ = y₀ := funext fun i => by fin_cases i <;> simp [htoR2, z₀]
    rwa [this]
  have hev_F : F =ᶠ[𝓝 z₀] 0 := by
    have hopen : IsOpen (toR2 ⁻¹' Dᶜ) := hD.isOpen_compl.preimage toR2.continuous
    filter_upwards [hopen.mem_nhds hz₀_in] with ζ hζ
    have h0 : Wv (toR2 ζ) = 0 := hz (std 3) (toR2 ζ) hζ trivial
    apply Complex.ext <;> simp [F, u, v, h0]
  have hF_zero : ∀ z : ℂ, F z = 0 := fun z =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun ζ _ => hF_diff.analyticAt ζ) isPreconnected_univ (mem_univ z₀) hev_F (mem_univ z)
  have hu_zero : u = 0 := funext fun q => by
    let z : ℂ := ⟨q 0, q 1⟩
    have hq : toR2 z = q := funext fun i => by fin_cases i <;> simp [htoR2, z]
    have h := congrArg Complex.re (hF_zero z)
    simpa [F, hq] using h
  have hv_zero : v = 0 := funext fun q => by
    let z : ℂ := ⟨q 0, q 1⟩
    have hq : toR2 z = q := funext fun i => by fin_cases i <;> simp [htoR2, z]
    have h := congrArg Complex.im (hF_zero z)
    simpa [F, hq] using h
  have hWv0 : Wv = 0 := funext fun q => by
    have hc0 : Wv q 2 = 0 := by
      have := (hCR q).1
      have h0 : fderiv ℝ (0 : R 2 → ℝ) q = 0 := fderiv_const_apply 0
      rw [hu_zero, h0] at this; simpa using this.symm
    have ha0 : Wv q 0 = 0 := by
      have := congrFun hu_zero q; dsimp only [u] at this; rw [hc0, mul_zero, add_zero] at this; exact this
    have hb0 : Wv q 1 = 0 := by
      have := congrFun hv_zero q; dsimp only [v] at this; rw [hc0, mul_zero, add_zero] at this; exact this
    funext i; fin_cases i <;> assumption
  have hd' : IsOpen (Curved.domain paraboloid (std 2) (std 3)) := by
    have e : Curved.domain paraboloid (std 2) (std 3) = univ :=
      Set.ext fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
    rw [e]; exact isOpen_univ
  have hY : OnPatch (Curved.domain paraboloid (std 2) (std 3)) (V (std 3) ∘ (std 2).val.symm) := by
    change OnPatch _ (Wv ∘ (std 2).val.symm)
    rw [hWv0]; exact fun _ => contDiffAt_const
  have he' := (read_hol hd' p hY).zero (fun x r => by
    rw [read_val hd' p hY]
    change Wv x.val r = 0
    rw [hWv0]; rfl) p
  change cut k (readField p (V (std 3) ∘ (std 2).val.symm) p) = 0
  rw [he', map_zero]

/-- `paraboloid` is NOT `KernelRigid 2`, witnessed by the explicit cubic global bending
`V(x, y) = (-2 x³, 2 y³, 3 x² - 3 y²)`. -/
theorem paraboloid_not_kernelRigid : ¬ KernelRigid 2 paraboloid := by
  intro hKR
  let V : R 2 → R 3 := fun p => ![-2 * p 0 ^ 3, 2 * p 1 ^ 3, 3 * p 0 ^ 2 - 3 * p 1 ^ 2]
  have hV_cd : ContDiff ℝ ∞ V := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const.mul ((contDiff_apply ℝ _ 0).pow 3)
    · exact contDiff_const.mul ((contDiff_apply ℝ _ 1).pow 3)
    · exact (contDiff_const.mul ((contDiff_apply ℝ _ 0).pow 2)).sub
        (contDiff_const.mul ((contDiff_apply ℝ _ 1).pow 2))
  have hV_fd (p v : R 2) :
      fderiv ℝ V p v = ![-6 * p 0 ^ 2 * v 0, 6 * p 1 ^ 2 * v 1, 6 * p 0 * v 0 - 6 * p 1 * v 1] := by
    have hhas : HasFDerivAt V
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => (-6 * p 0 ^ 2) • p2 0
          | ⟨1, _⟩ => (6 * p 1 ^ 2) • p2 1
          | ⟨2, _⟩ => (6 * p 0) • p2 0 - (6 * p 1) • p2 1) p := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · exact hasFDerivAt_congr_deriv ((((p2 0).hasFDerivAt (x := p)).pow 3).const_mul (-2)) (by ext w; simp [p2]; ring)
      · exact hasFDerivAt_congr_deriv ((((p2 1).hasFDerivAt (x := p)).pow 3).const_mul 2) (by ext w; simp [p2]; ring)
      · have h0 := (((p2 0).hasFDerivAt (x := p)).pow 2).const_mul 3
        have h1 := (((p2 1).hasFDerivAt (x := p)).pow 2).const_mul 3
        exact hasFDerivAt_congr_deriv (h0.sub h1) (by ext w; simp [p2]; ring)
    rw [hhas.fderiv]; funext i; fin_cases i <;> simp [p2]
  have hbend : BendsOn 2 paraboloid V univ := by
    intro c p _ _
    rw [r2_chart_eq c]
    refine ⟨hV_cd.contDiffAt, ?_⟩
    funext i j
    change ∑ r : Fin 3, (fderiv ℝ paraboloid p (basisVector i) r * fderiv ℝ V p (basisVector j) r +
        fderiv ℝ paraboloid p (basisVector j) r * fderiv ℝ V p (basisVector i) r) = 0
    simp only [Fin.sum_univ_three, paraboloid_fderiv, hV_fd]
    fin_cases i <;> fin_cases j <;> simp [basisVector] <;> ring
  obtain ⟨A, b, _, hK⟩ := (hKR univ isOpen_univ isConnected_univ V).mp hbend
  -- Evaluate `V ![t, 0] 0 = -2 t³` against `(A *ᵥ paraboloid ![t, 0] + b) 0 = A 0 0 * t + A 0 2 * (t² / 2) + b 0` at `t = 0, 1, -1, 2`!
  have hev (t : ℝ) : -2 * t ^ 3 = A 0 0 * t + A 0 2 * (t ^ 2 / 2) + b 0 := by
    have h := congrFun (hK ![t, 0] trivial) 0
    simp [V, paraboloid, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
    linarith
  have h0 := hev 0
  have h1 := hev 1
  have hm1 := hev (-1)
  have h2 := hev 2
  linarith

/-- **EXACT SEPARATION at critical dimension `q = s_2 = 3`**:
`Vanishes 2 X` does NOT imply `KernelRigid 2 X` (witnessed by `paraboloid`), in sharp contrast
to `q < s_n` where `Vanishes` and `KernelRigid` both hold generically! -/
theorem vanishes_not_implies_kernelRigid_two_three :
    ∃ X : R 2 → R 3, Immersion 2 X ∧ Vanishes 2 X ∧ ¬ KernelRigid 2 X :=
  ⟨paraboloid, paraboloid_immersion, paraboloid_vanishes, paraboloid_not_kernelRigid⟩

private lemma saddle_contDiff : ContDiff ℝ ∞ saddle := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ _ 0
  · exact contDiff_apply ℝ _ 1
  · exact (contDiff_apply ℝ _ 0).mul (contDiff_apply ℝ _ 1)

private lemma saddle_fderiv (p v : R 2) :
    fderiv ℝ saddle p v = ![v 0, v 1, p 1 * v 0 + p 0 * v 1] := by
  have hhas : HasFDerivAt saddle
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => p2 0
        | ⟨1, _⟩ => p2 1
        | ⟨2, _⟩ => p 1 • p2 0 + p 0 • p2 1) p := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (p2 0).hasFDerivAt
    · exact (p2 1).hasFDerivAt
    · have hmul := (p2 0).hasFDerivAt.mul ((p2 1).hasFDerivAt (x := p))
      exact hasFDerivAt_congr_deriv hmul (by ext w; simp [p2]; ring)
  rw [hhas.fderiv]; funext i; fin_cases i <;> simp [p2]

theorem saddle_immersion : Immersion 2 saddle := by
  refine ⟨fun c => by rw [r2_chart_eq c]; exact saddle_contDiff.contDiffOn, fun c p _ => ?_⟩
  rw [r2_chart_eq c]
  intro u v huv
  change fderiv ℝ saddle p u = fderiv ℝ saddle p v at huv
  funext i; fin_cases i
  · simpa [saddle_fderiv] using congrFun huv 0
  · simpa [saddle_fderiv] using congrFun huv 1

/-- Every compactly supported smooth bending of the hyperbolic saddle `X₋(x, y) = (x, y, x y)`
vanishes identically (solving the wave equations `u_x = 0`, `v_y = 0`, `2 c = u_y + v_x`). -/
theorem saddle_compact_bending_zero {V : R 2 → R 3} (hbend : BendsOn 2 saddle V univ)
    {K : Set (R 2)} (hK : IsCompact K) (hsupp : ∀ p : R 2, p ∉ K → V p = 0) :
    ∀ p : R 2, V p = 0 := by
  have hV_cd : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.mpr fun q => (hbend (std 2) q trivial trivial).1
  obtain ⟨rad, hR⟩ := hK.isBounded.subset_closedBall (0 : R 2)
  let M : ℝ := max 1 rad + 1
  have hV_out (q : R 2) (hq : M ≤ |q 0| ∨ M ≤ |q 1|) : V q = 0 := by
    apply hsupp q
    intro hqK
    have hqR : ‖q‖ ≤ rad := mem_closedBall_zero_iff.mp (hR hqK)
    rcases hq with h0 | h1
    · have := (Real.norm_eq_abs _ ▸ norm_le_pi_norm q 0).trans hqR; linarith [le_max_right (1 : ℝ) rad]
    · have := (Real.norm_eq_abs _ ▸ norm_le_pi_norm q 1).trans hqR; linarith [le_max_right (1 : ℝ) rad]
  have heqs (q : R 2) :
      Dx V q 0 + q 1 * Dx V q 2 = 0 ∧
      Dy V q 1 + q 0 * Dy V q 2 = 0 ∧
      Dy V q 0 + Dx V q 1 + q 1 * Dy V q 2 + q 0 * Dx V q 2 = 0 := by
    have h00 := congrFun (congrFun (hbend (std 2) q trivial trivial).2 0) 0
    have h11 := congrFun (congrFun (hbend (std 2) q trivial trivial).2 1) 1
    have h01 := congrFun (congrFun (hbend (std 2) q trivial trivial).2 0) 1
    change ∑ r : Fin 3, (fderiv ℝ saddle q (basisVector 0) r * Dx V q r +
        fderiv ℝ saddle q (basisVector 0) r * Dx V q r) = 0 at h00
    change ∑ r : Fin 3, (fderiv ℝ saddle q (basisVector 1) r * Dy V q r +
        fderiv ℝ saddle q (basisVector 1) r * Dy V q r) = 0 at h11
    change ∑ r : Fin 3, (fderiv ℝ saddle q (basisVector 0) r * Dy V q r +
        fderiv ℝ saddle q (basisVector 1) r * Dx V q r) = 0 at h01
    simp [Fin.sum_univ_three, saddle_fderiv, basisVector] at h00 h11 h01
    exact ⟨by linarith, by linarith, by linarith⟩
  let u : R 2 → ℝ := fun q => V q 0 + q 1 * V q 2
  let v : R 2 → ℝ := fun q => V q 1 + q 0 * V q 2
  have hu_fd (q : R 2) :
      HasFDerivAt u (p3 0 ∘L fderiv ℝ V q +
        q 1 • (p3 2 ∘L fderiv ℝ V q) +
        V q 2 • p2 1) q := by
    have h0 := (p3 0).hasFDerivAt.comp q (hV_cd.differentiable (by simp) q).hasFDerivAt
    have h2 := (p3 2).hasFDerivAt.comp q (hV_cd.differentiable (by simp) q).hasFDerivAt
    exact hasFDerivAt_congr_deriv (h0.add ((p2 1).hasFDerivAt.mul h2)) (by ext w; simp [p2, p3]; ring)
  have hv_fd (q : R 2) :
      HasFDerivAt v (p3 1 ∘L fderiv ℝ V q +
        q 0 • (p3 2 ∘L fderiv ℝ V q) +
        V q 2 • p2 0) q := by
    have h1 := (p3 1).hasFDerivAt.comp q (hV_cd.differentiable (by simp) q).hasFDerivAt
    have h2 := (p3 2).hasFDerivAt.comp q (hV_cd.differentiable (by simp) q).hasFDerivAt
    exact hasFDerivAt_congr_deriv (h1.add ((p2 0).hasFDerivAt.mul h2)) (by ext w; simp [p2, p3]; ring)
  -- `∂_x u = 0` and `∂_y v = 0`, so `u(x, y) = u(M, y) = 0` and `v(x, y) = v(x, M) = 0`!
  have hu_zero (q : R 2) : u q = 0 := by
    have hconst : u ![q 0, q 1] = u ![M, q 1] := by
      have hderiv0 : ∀ x : ℝ, HasDerivAt (fun s => u ![s, q 1]) 0 x := fun x => by
        have hcomp := (hu_fd ![x, q 1]).comp_hasDerivAt x (hasDerivAt_pair_x x (q 1))
        refine hasDerivAt_congr_deriv hcomp ?_
        have h1 := (heqs ![x, q 1]).1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        change Dx V ![x, q 1] 0 + q 1 * Dx V ![x, q 1] 2 + V ![x, q 1] 2 * 0 = 0
        linarith
      exact is_const_of_deriv_eq_zero (fun x => (hderiv0 x).differentiableAt)
        (fun x => (hderiv0 x).deriv) (q 0) M
    have hq : ![q 0, q 1] = q := funext fun i => by fin_cases i <;> rfl
    rw [← hq, hconst]
    have hV0 : V ![M, q 1] = 0 := hV_out ![M, q 1] (Or.inl (by
      simp only [Matrix.cons_val_zero]
      rw [abs_of_nonneg (by linarith [le_max_left (1 : ℝ) rad])]))
    simp [u, hV0]
  have hv_zero (q : R 2) : v q = 0 := by
    have hconst : v ![q 0, q 1] = v ![q 0, M] := by
      have hderiv0 : ∀ y : ℝ, HasDerivAt (fun t => v ![q 0, t]) 0 y := fun y => by
        have hcomp := (hv_fd ![q 0, y]).comp_hasDerivAt y (hasDerivAt_pair_y (q 0) y)
        refine hasDerivAt_congr_deriv hcomp ?_
        have h2 := (heqs ![q 0, y]).2.1
        simp only [Matrix.cons_val_zero] at h2
        change Dy V ![q 0, y] 1 + q 0 * Dy V ![q 0, y] 2 + V ![q 0, y] 2 * 0 = 0
        linarith
      exact is_const_of_deriv_eq_zero (fun y => (hderiv0 y).differentiableAt)
        (fun y => (hderiv0 y).deriv) (q 1) M
    have hq : ![q 0, q 1] = q := funext fun i => by fin_cases i <;> rfl
    rw [← hq, hconst]
    have hV0 : V ![q 0, M] = 0 := hV_out ![q 0, M] (Or.inr (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_of_nonneg (by linarith [le_max_left (1 : ℝ) rad])]))
    simp [v, hV0]
  -- Since `u ≡ 0` and `v ≡ 0`, `2 V_2 = u_y + v_x = 0`, so `V ≡ 0`!
  intro q
  have huf0 : fderiv ℝ u q (basisVector 1) = 0 := by
    have : u = 0 := funext hu_zero
    have h0 : fderiv ℝ (0 : R 2 → ℝ) q = 0 := fderiv_const_apply 0
    rw [this, h0]; rfl
  have hvf0 : fderiv ℝ v q (basisVector 0) = 0 := by
    have : v = 0 := funext hv_zero
    have h0 : fderiv ℝ (0 : R 2 → ℝ) q = 0 := fderiv_const_apply 0
    rw [this, h0]; rfl
  rw [(hu_fd q).fderiv] at huf0
  rw [(hv_fd q).fderiv] at hvf0
  have h3 := (heqs q).2.2
  have hc0 : V q 2 = 0 := by
    change Dy V q 0 + q 1 * Dy V q 2 + V q 2 * 1 = 0 at huf0
    change Dx V q 1 + q 0 * Dx V q 2 + V q 2 * 1 = 0 at hvf0
    linarith
  have ha0 : V q 0 = 0 := by have := hu_zero q; dsimp only [u] at this; rw [hc0, mul_zero, add_zero] at this; exact this
  have hb0 : V q 1 = 0 := by have := hv_zero q; dsimp only [v] at this; rw [hc0, mul_zero, add_zero] at this; exact this
  funext i; fin_cases i <;> assumption

/-- **Hyperbolic Phase Separation at `saddle`**:
unlike the elliptic `paraboloid` (which satisfies `Vanishes 2`), the hyperbolic `saddle`
FAILS ALL FOUR predicates `Abundant 2`, `Extends 2`, `Vanishes 2`, and `KernelRigid 2`!
(Characteristic waves supported in a closed half-plane `{y ≥ 1}` refute `Vanishes 2`, while
`saddle_compact_bending_zero` refutes `Abundant 2` and `Extends 2`.) -/
theorem saddle_phase_separation :
    ¬ Abundant 2 saddle ∧ ¬ Extends 2 saddle ∧ ¬ Vanishes 2 saddle ∧ ¬ KernelRigid 2 saddle := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `¬ Abundant 2 saddle` (by `saddle_compact_bending_zero` on `closedBall 0 1`)
    intro hAb
    let p0 : Curved.domain saddle (std 2) (std 3) := ⟨0, trivial, trivial⟩
    obtain ⟨k, hk⟩ := hAb (std 2) p0 (closedBall 0 1) isClosed_closedBall (by
      rw [mem_interior_iff_mem_nhds]; exact closedBall_mem_nhds 0 one_pos)
    have hbot : space (identityMetric 3) (closedBall 0 1) p0 k = ⊥ := by
      refine bot_unique (Submodule.span_le.mpr ?_)
      rintro v ⟨V, hv, hz, rfl⟩
      have hV0 : V (std 3) = 0 := funext fun q =>
        saddle_compact_bending_zero (bends_iff.mp hv) (isCompact_closedBall 0 1)
          (fun r hr => hz (std 3) r hr trivial) q
      have hd' : IsOpen (Curved.domain saddle (std 2) (std 3)) := by
        have e : Curved.domain saddle (std 2) (std 3) = univ :=
          Set.ext fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
        rw [e]; exact isOpen_univ
      have hY : OnPatch (Curved.domain saddle (std 2) (std 3)) (V (std 3) ∘ (std 2).val.symm) := by
        rw [hV0]; exact fun _ => contDiffAt_const
      have he' := (read_hol hd' p0 hY).zero (fun x r => by rw [read_val hd' p0 hY, hV0]; rfl) p0
      change cut k (readField p0 (V (std 3) ∘ (std 2).val.symm) p0) = 0
      rw [he', map_zero]
    change 0 < Module.finrank ℝ (space (identityMetric 3) (closedBall 0 1) p0 k) at hk
    rw [hbot] at hk; simp at hk
  · -- `¬ Extends 2 saddle` (by `saddle_compact_bending_zero` on compact `D`)
    intro hExt
    obtain ⟨W, D, _, h0W, _, hD_comp, _, H⟩ :=
      hExt (ball 0 1) isOpen_ball {0} isCompact_singleton (by simp [mem_ball_self one_pos])
    let V : R 2 → R 3 := fun _ => ![1, 0, 0]
    have hV_bend : BendsOn 2 saddle V (ball 0 1) := by
      intro c x _ _; rw [r2_chart_eq c]
      refine ⟨contDiffAt_const, ?_⟩; funext i j
      change ∑ r : Fin 3, (partialMap saddle (std 2) x i r * (fderiv ℝ V x (basisVector j) r) +
          partialMap saddle (std 2) x j r * (fderiv ℝ V x (basisVector i) r)) = 0
      simp [V]
    obtain ⟨Z, hZ_bend, hZW, hZout⟩ := H V hV_bend
    have hZ0 := saddle_compact_bending_zero hZ_bend hD_comp (fun p hp => hZout hp) 0
    have h1 := congrFun (hZW (h0W (mem_singleton 0))) 0
    rw [hZ0] at h1; simp [V] at h1
  · -- `¬ Vanishes 2 saddle`: characteristic bending supported in `D = {p | 1 ≤ p 1}`!
    intro hVan
    let β : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    -- Define `V(x, y) = (β(y) - y β'(y) / 2, -x β'(y) / 2, β'(y) / 2)`!
    let Wv : R 2 → R 3 := fun p =>
      ![β (p 1) - p 1 * deriv β (p 1) / 2, -p 0 * deriv β (p 1) / 2, deriv β (p 1) / 2]
    have hWv_cd : ContDiff ℝ ∞ Wv := by
      have hβ : ContDiff ℝ ∞ β := β.contDiff
      have hβ' : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.mp hβ).2
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (hβ.comp (contDiff_apply ℝ _ 1)).sub
          (((contDiff_apply ℝ _ 1).mul (hβ'.comp (contDiff_apply ℝ _ 1))).div_const 2)
      · exact (((contDiff_apply ℝ _ 0).neg).mul (hβ'.comp (contDiff_apply ℝ _ 1))).div_const 2
      · exact (hβ'.comp (contDiff_apply ℝ _ 1)).div_const 2
    have hWv_fd (p v : R 2) :
        fderiv ℝ Wv p v =
          ![(deriv β (p 1) / 2 - p 1 * deriv (deriv β) (p 1) / 2) * v 1,
            -(deriv β (p 1) / 2) * v 0 - (p 0 * deriv (deriv β) (p 1) / 2) * v 1,
            (deriv (deriv β) (p 1) / 2) * v 1] := by
      have hβ_d (t : ℝ) : HasDerivAt β (deriv β t) t :=
        (β.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t).hasDerivAt
      have hβ'_d (t : ℝ) : HasDerivAt (deriv β) (deriv (deriv β) t) t :=
        (((contDiff_infty_iff_deriv.mp β.contDiff).2).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t).hasDerivAt
      have hp0 : HasFDerivAt (fun q : R 2 => q 0) (p2 0) p := (p2 0).hasFDerivAt
      have hp1 : HasFDerivAt (fun q : R 2 => q 1) (p2 1) p := (p2 1).hasFDerivAt
      have hβ1 := (hβ_d (p 1)).comp_hasFDerivAt p hp1
      have hβ'1 := (hβ'_d (p 1)).comp_hasFDerivAt p hp1
      have hdiv2 {f : R 2 → ℝ} {L : R 2 →L[ℝ] ℝ} (hf : HasFDerivAt f L p) :
          HasFDerivAt (fun q => f q / 2) ((1 / 2 : ℝ) • L) p := by
        have h := hf.const_mul (1 / 2 : ℝ)
        have heq : (fun q => (1 / 2 : ℝ) * f q) = fun q => f q / 2 := funext fun q => by ring
        rwa [heq] at h
      have hhas : HasFDerivAt Wv
          (ContinuousLinearMap.pi fun i : Fin 3 =>
            match i with
            | ⟨0, _⟩ => (deriv β (p 1) / 2 - p 1 * deriv (deriv β) (p 1) / 2) • p2 1
            | ⟨1, _⟩ => (-(deriv β (p 1) / 2)) • p2 0 -
                (p 0 * deriv (deriv β) (p 1) / 2) • p2 1
            | ⟨2, _⟩ => (deriv (deriv β) (p 1) / 2) • p2 1) p := by
        refine hasFDerivAt_pi.mpr fun i => ?_
        fin_cases i
        · exact hasFDerivAt_congr_deriv (hβ1.sub (hdiv2 (hp1.mul hβ'1))) (by ext w; simp [p2]; ring)
        · exact hasFDerivAt_congr_deriv (hdiv2 (hp0.neg.mul hβ'1)) (by ext w; simp [p2]; ring)
        · exact hasFDerivAt_congr_deriv (hdiv2 hβ'1) (by ext w; simp [p2]; ring)
      rw [hhas.fderiv]; funext i; fin_cases i <;> simp [p2]
    have hbend : BendsOn 2 saddle Wv univ := by
      intro c p _ _; rw [r2_chart_eq c]
      refine ⟨hWv_cd.contDiffAt, ?_⟩
      funext i j
      change ∑ r : Fin 3, (fderiv ℝ saddle p (basisVector i) r * fderiv ℝ Wv p (basisVector j) r +
          fderiv ℝ saddle p (basisVector j) r * fderiv ℝ Wv p (basisVector i) r) = 0
      simp only [Fin.sum_univ_three, saddle_fderiv, hWv_fd]
      fin_cases i <;> fin_cases j <;> simp [basisVector] <;> ring
    let D : Set (R 2) := {p : R 2 | 1 ≤ p 1}
    have hD_closed : IsClosed D := isClosed_le continuous_const (continuous_apply 1)
    have hD_ne : Dᶜ.Nonempty := ⟨0, by simp [D]⟩
    have hWv_out (p : R 2) (hp : p ∈ Dᶜ) : Wv p = 0 := by
      have hlt : p 1 < 1 := not_le.mp hp
      have hev : (β : ℝ → ℝ) =ᶠ[𝓝 (p 1)] fun _ => 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
        have ht1 : t < 1 := Set.mem_Iio.mp ht
        exact β.zero_of_le_dist (by
          rw [Real.dist_eq]; dsimp only [β]; rw [abs_of_neg (by linarith)]; linarith)
      have hβ0 : β (p 1) = 0 := hev.self_of_nhds
      have hβ'0 : deriv β (p 1) = 0 := by rw [hev.deriv_eq, deriv_const]
      funext i; fin_cases i <;> simp [Wv, hβ0, hβ'0]
    let p2pt : Curved.domain saddle (std 2) (std 3) := ⟨![0, 2], trivial, trivial⟩
    have hbot := hVan (std 2) p2pt D hD_closed hD_ne 1
    let Vfield : Chart 3 (R 3) → R 2 → R 3 := fun _ => Wv
    have hVmem : cut 1 (readField p2pt (Vfield (std 3) ∘ (std 2).val.symm) p2pt) ∈
        space (identityMetric 3) D p2pt 1 :=
      Submodule.subset_span ⟨Vfield, bends_iff.mpr hbend, fun d z hz _ => hWv_out z hz, rfl⟩
    rw [hbot, Submodule.mem_bot] at hVmem
    -- Evaluate order-0 jet at `p2pt = ![0, 2]`: `Wv ![0, 2] 0 = β 2 - 2 * 0 / 2 = 1 ≠ 0`!
    have hβ2 : β 2 = 1 := β.one_of_mem_closedBall (by simp [β])
    have hβ'2 : deriv β 2 = 0 := by
      have hev : (β : ℝ → ℝ) =ᶠ[𝓝 (2 : ℝ)] fun _ => 1 := by
        filter_upwards [Metric.ball_mem_nhds (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        exact β.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
      rw [hev.deriv_eq, deriv_const]
    have hd' : IsOpen (Curved.domain saddle (std 2) (std 3)) := by
      have e : Curved.domain saddle (std 2) (std 3) = univ :=
        Set.ext fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
      rw [e]; exact isOpen_univ
    have hY : OnPatch (Curved.domain saddle (std 2) (std 3)) (Vfield (std 3) ∘ (std 2).val.symm) :=
      fun _ => hWv_cd.contDiffAt
    have hval := read_val hd' p2pt hY p2pt 0
    have h0 := congrFun hVmem ((0 : Fin 3), (fun _ : Fin 2 => (0 : Fin 1)))
    have hcoord0 : coord (fun _ : Fin 2 => (0 : Fin 1)) = 0 := funext fun _ => rfl
    change readField p2pt (Vfield (std 3) ∘ (std 2).val.symm) p2pt 0 (coord (fun _ : Fin 2 => (0 : Fin 1))) = 0 at h0
    rw [hcoord0, hval] at h0
    change Wv ![0, 2] 0 = 0 at h0
    simp [Wv, hβ2, hβ'2] at h0
  · -- `¬ KernelRigid 2 saddle`, witnessed by `V(x, y) = (-4 x³ y, -2 x⁴, 4 x³)`!
    intro hKR
    let V : R 2 → R 3 := fun p => ![-4 * p 0 ^ 3 * p 1, -2 * p 0 ^ 4, 4 * p 0 ^ 3]
    have hV_cd : ContDiff ℝ ∞ V := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (contDiff_const.mul ((contDiff_apply ℝ _ 0).pow 3)).mul (contDiff_apply ℝ _ 1)
      · exact contDiff_const.mul ((contDiff_apply ℝ _ 0).pow 4)
      · exact contDiff_const.mul ((contDiff_apply ℝ _ 0).pow 3)
    have hV_fd (p v : R 2) :
        fderiv ℝ V p v =
          ![-12 * p 0 ^ 2 * p 1 * v 0 - 4 * p 0 ^ 3 * v 1, -8 * p 0 ^ 3 * v 0, 12 * p 0 ^ 2 * v 0] := by
      have hp0 := (p2 0).hasFDerivAt (x := p)
      have hp1 := (p2 1).hasFDerivAt (x := p)
      have hhas : HasFDerivAt V
          (ContinuousLinearMap.pi fun i : Fin 3 =>
            match i with
            | ⟨0, _⟩ => (-12 * p 0 ^ 2 * p 1) • p2 0 - (4 * p 0 ^ 3) • p2 1
            | ⟨1, _⟩ => (-8 * p 0 ^ 3) • p2 0
            | ⟨2, _⟩ => (12 * p 0 ^ 2) • p2 0) p := by
        refine hasFDerivAt_pi.mpr fun i => ?_
        fin_cases i
        · exact hasFDerivAt_congr_deriv (((hp0.pow 3).const_mul (-4)).mul hp1) (by ext w; simp [p2]; ring)
        · exact hasFDerivAt_congr_deriv ((hp0.pow 4).const_mul (-2)) (by ext w; simp [p2]; ring)
        · exact hasFDerivAt_congr_deriv ((hp0.pow 3).const_mul 4) (by ext w; simp [p2]; ring)
      rw [hhas.fderiv]; funext i; fin_cases i <;> simp [p2]
    have hbend : BendsOn 2 saddle V univ := by
      intro c p _ _; rw [r2_chart_eq c]
      refine ⟨hV_cd.contDiffAt, ?_⟩
      funext i j
      change ∑ r : Fin 3, (fderiv ℝ saddle p (basisVector i) r * fderiv ℝ V p (basisVector j) r +
          fderiv ℝ saddle p (basisVector j) r * fderiv ℝ V p (basisVector i) r) = 0
      simp only [Fin.sum_univ_three, saddle_fderiv, hV_fd]
      fin_cases i <;> fin_cases j <;> simp [basisVector] <;> ring
    obtain ⟨A, b, _, hK⟩ := (hKR univ isOpen_univ isConnected_univ V).mp hbend
    have hev (t : ℝ) : 4 * t ^ 3 = A 2 0 * t + b 2 := by
      have h := congrFun (hK ![t, 0] trivial) 2
      simp [V, saddle, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      linarith
    have h0 := hev 0
    have h1 := hev 1
    have h2 := hev 2
    linarith

end DimTwoThree

end Gromov.Freedom.Critical
end
