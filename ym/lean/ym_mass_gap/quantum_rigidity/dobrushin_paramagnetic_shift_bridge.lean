module

public import ym_mass_gap.quantum_rigidity.paramagnetic_gtg_blocking
public import ym_mass_gap.master_assembly.su2_schwinger_dyson
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Single-link SU(2) estimates, background fields and conditional scale changes

The Haar calculation bounds the directional susceptibility by one quarter of
the squared direction norm. Changing a single staple then changes any continuous
test in [0,1] by at most `|β| / 2`. The factors 18 and 14 in the row tests are
numerical inputs. Using them for a particular action requires verifying its
conditional laws and counting its interactions.

The other estimates concern the two-dimensional covariant Laplacian, a paired
spin spectrum, and shifted finite traces. The thermal bound uses separate
pressure and transfer hypotheses. The final SU(2) descent argument assumes
a positive sequence and a fixed decrease only while the coupling exceeds
`1/10`. No physical blocking map or continuum theory is constructed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace YMMassGap.QuantumRigidity.DobrushinParamagneticShift

open Complex Real Filter Topology Matrix MeasureTheory Set BigOperators
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.ThermalVacuumBridge
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.NonAbelianBianchiTwistRG
open YMMassGap.QuantumRigidity.ParamagneticGTGBlocking
open YMMassGap.ThermalBridge
open Gromov.Quantum.Thermal
open scoped Matrix

/-! ## Part 1. SU(2) single-link variance and the effect of changing one staple -/

/-- The unit basis vector $e_0 = (1, 0, 0, 0) \in \mathbb{R}^4$. -/
def e0Vec : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Single-link $SU(2)$ Boltzmann partition function $Z(V) = \int_{SU(2)} e^{\langle u, V \rangle}\,du$. -/
def su2Z (v : Fin 4 → ℝ) : ℝ :=
  ∫ u : SU2, Real.exp (qdot u.1 v) ∂su2Haar

/-- Single-link $SU(2)$ Boltzmann expectation $\mathbb{E}_V[f]$. -/
def su2Expect (v : Fin 4 → ℝ) (f : SU2 → ℝ) : ℝ :=
  (∫ u : SU2, f u * Real.exp (qdot u.1 v) ∂su2Haar) / su2Z v

/-- Single-link $SU(2)$ Boltzmann variance $\operatorname{Var}_V(f)$. -/
def su2Var (v : Fin 4 → ℝ) (f : SU2 → ℝ) : ℝ :=
  su2Expect v (fun u => (f u - su2Expect v f) ^ 2)

/-- Radial mean magnetization $u(r) = \mathbb{E}_{r e_0}[u_0]$ on $S^3$. -/
def su2Mean (r : ℝ) : ℝ :=
  su2Expect (fun k => r * e0Vec k) (fun u => u.1 0)

/-- Smooth algebraic Riccati lower barrier $v(r) = \frac{3r}{2(\sqrt{3r^2 + 9} + 3)}$ on $\mathbb{R}$. -/
def su2RiccatiBarrier (r : ℝ) : ℝ :=
  3 * r / (2 * (Real.sqrt (3 * r ^ 2 + 9) + 3))

private lemma su2_integrable_of_cont {f : SU2 → ℝ} (hf : Continuous f) :
    Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma su2Z_pos (v : Fin 4 → ℝ) : 0 < su2Z v := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq v)) ≤ Real.exp (qdot u.1 v) := by
    intro u
    apply Real.exp_monotone
    have hsq : (qdot u.1 v) ^ 2 ≤ qnormSq v := by simpa [qnormSq_su2] using qdot_sq_le u.1 v
    have habs : |qdot u.1 v| ≤ Real.sqrt (qnormSq v) :=
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rwa [sq_abs])
    exact neg_le_of_abs_le habs
  have hle : ∫ _u : SU2, Real.exp (-Real.sqrt (qnormSq v)) ∂su2Haar ≤
      ∫ u : SU2, Real.exp (qdot u.1 v) ∂su2Haar :=
    integral_mono (integrable_const _) (su2_integrable_of_cont (continuous_qdot_su2 v).rexp) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma qdot_e0 (u : SU2) (r : ℝ) : qdot u.1 (fun k => r * e0Vec k) = r * u.1 0 := by
  unfold qdot e0Vec; simp; ring

private lemma su2Expect_const (v : Fin 4 → ℝ) (c : ℝ) : su2Expect v (fun _ => c) = c := by
  unfold su2Expect
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ c (su2Z_pos v).ne'

private lemma su2Expect_add (v : Fin 4 → ℝ) (f g : SU2 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    su2Expect v (fun u => f u + g u) = su2Expect v f + su2Expect v g := by
  unfold su2Expect
  have h1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hf.mul (continuous_qdot_su2 v).rexp)
  have h2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hg.mul (continuous_qdot_su2 v).rexp)
  simp_rw [add_mul]
  rw [integral_add h1 h2, add_div]

private lemma su2Expect_sub (v : Fin 4 → ℝ) (f g : SU2 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    su2Expect v (fun u => f u - g u) = su2Expect v f - su2Expect v g := by
  unfold su2Expect
  have h1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hf.mul (continuous_qdot_su2 v).rexp)
  have h2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 v)) su2Haar :=
    su2_integrable_of_cont (hg.mul (continuous_qdot_su2 v).rexp)
  simp_rw [sub_mul]
  rw [integral_sub h1 h2, sub_div]

private lemma su2Expect_const_mul (v : Fin 4 → ℝ) (c : ℝ) (f : SU2 → ℝ) :
    su2Expect v (fun u => c * f u) = c * su2Expect v f := by
  unfold su2Expect
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

private lemma su2Expect_nonneg (v : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : ∀ u, 0 ≤ f u) :
    0 ≤ su2Expect v f :=
  div_nonneg (integral_nonneg fun u => mul_nonneg (hf u) (Real.exp_pos _).le) (su2Z_pos v).le

private lemma su2Var_eq_sub_sq (v : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : Continuous f) :
    su2Var v f = su2Expect v (fun u => f u ^ 2) - (su2Expect v f) ^ 2 := by
  unfold su2Var
  set m := su2Expect v f
  have hexp : (fun u => (f u - m) ^ 2) = fun u => (f u ^ 2 - (2 * m) * f u) + m ^ 2 := by
    funext u; ring
  rw [hexp,
    su2Expect_add v (fun u => f u ^ 2 - (2 * m) * f u) (fun _ => m ^ 2)
      ((hf.pow 2).sub (continuous_const.mul hf)) continuous_const,
    su2Expect_sub v (fun u => f u ^ 2) (fun u => (2 * m) * f u)
      (hf.pow 2) (continuous_const.mul hf),
    su2Expect_const_mul, su2Expect_const]
  ring

private lemma su2Expect_mono (v : Fin 4 → ℝ) (f g : SU2 → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ u, f u ≤ g u) :
    su2Expect v f ≤ su2Expect v g := by
  have hsub := su2Expect_nonneg v (f := fun u => g u - f u) (fun u => sub_nonneg.mpr (hle u))
  rw [su2Expect_sub v g f hg hf] at hsub
  linarith

private lemma su2_cauchy_schwarz (v : Fin 4 → ℝ) (f g : SU2 → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    (su2Expect v (fun u => f u * g u)) ^ 2 ≤
      su2Expect v (fun u => f u ^ 2) * su2Expect v (fun u => g u ^ 2) := by
  set a := su2Expect v (fun u => f u ^ 2)
  set b := su2Expect v (fun u => f u * g u)
  set c := su2Expect v (fun u => g u ^ 2)
  have ha : 0 ≤ a := su2Expect_nonneg v (fun u => sq_nonneg _)
  have hc : 0 ≤ c := su2Expect_nonneg v (fun u => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have hnn := su2Expect_nonneg v (f := fun u => (t * f u + g u) ^ 2) (fun u => sq_nonneg _)
    have hexp : (fun u => (t * f u + g u) ^ 2) =
        fun u => (t ^ 2 * f u ^ 2 + (2 * t) * (f u * g u)) + g u ^ 2 := by
      funext u; ring
    rw [hexp,
      su2Expect_add v (fun u => t ^ 2 * f u ^ 2 + (2 * t) * (f u * g u)) (fun u => g u ^ 2)
        ((continuous_const.mul (hf.pow 2)).add (continuous_const.mul (hf.mul hg))) (hg.pow 2),
      su2Expect_add v (fun u => t ^ 2 * f u ^ 2) (fun u => (2 * t) * (f u * g u))
        (continuous_const.mul (hf.pow 2)) (continuous_const.mul (hf.mul hg)),
      su2Expect_const_mul, su2Expect_const_mul] at hnn
    linarith
  rcases ha.eq_or_lt with ha0 | hapos
  · have h1 : ∀ t : ℝ, 0 ≤ 2 * b * t + c := fun t => by simpa [← ha0] using hquad t
    have hb0 : b = 0 := by
      by_contra hne
      have hbad := h1 (-(c + 1) / (2 * b))
      have : 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by field_simp [hne]; ring
      linarith
    rw [hb0, ← ha0]; norm_num
  · have hmin := hquad (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [hapos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith

/-- Differentiating `t ↦ su2Expect (V + t • W) f` yields the exact Boltzmann covariance. -/
private lemma hasDerivAt_su2Expect_line (V W : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : Continuous f) (t₀ : ℝ) :
    let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
    HasDerivAt (fun t => su2Expect (Vt t) f)
      (su2Expect (Vt t₀) (fun u => (f u - su2Expect (Vt t₀) f) *
        (qdot u.1 W - su2Expect (Vt t₀) (fun u => qdot u.1 W)))) t₀ := by
  intro Vt
  have hdot : ∀ (t : ℝ) (u : SU2), qdot u.1 (Vt t) = qdot u.1 V + t * qdot u.1 W := by
    intro t u; unfold qdot Vt; ring
  have hderiv_int : ∀ {g : SU2 → ℝ}, Continuous g →
      HasDerivAt (fun t => ∫ u : SU2, g u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar)
        (∫ u : SU2, g u * qdot u.1 W * Real.exp (qdot u.1 (Vt t₀)) ∂su2Haar) t₀ := by
    intro g hg
    have hg_bdd : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ u : SU2, |g u| ≤ Mg := by
      obtain ⟨u_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (hg.abs.continuousOn)
      exact ⟨|g u_max|, abs_nonneg _, fun u => hmax (Set.mem_univ u)⟩
    obtain ⟨Mg, hMg0, hMg⟩ := hg_bdd
    let MV : ℝ := Real.sqrt (qnormSq V)
    let MW : ℝ := Real.sqrt (qnormSq W)
    let C : ℝ := Mg * MW * Real.exp (MV + (|t₀| + 1) * MW)
    have hV_bdd : ∀ u : SU2, |qdot u.1 V| ≤ MV := fun u =>
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg V)).mpr
        (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 V)
    have hW_bdd : ∀ u : SU2, |qdot u.1 W| ≤ MW := fun u =>
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg W)).mpr
        (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 W)
    let F : ℝ → SU2 → ℝ := fun t u => g u * Real.exp (qdot u.1 (Vt t))
    let F' : ℝ → SU2 → ℝ := fun t u => g u * qdot u.1 W * Real.exp (qdot u.1 (Vt t))
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := su2Haar) (F := F) (F' := F') (bound := fun _ => C)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Eventually.of_forall fun t => (hg.mul (continuous_qdot_su2 (Vt t)).rexp).aestronglyMeasurable)
      (su2_integrable_of_cont (hg.mul (continuous_qdot_su2 (Vt t₀)).rexp))
      ((hg.mul (continuous_qdot_su2 W)).mul (continuous_qdot_su2 (Vt t₀)).rexp).aestronglyMeasurable
      (Eventually.of_forall fun u t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_abs : |t| ≤ |t₀| + 1 := by
          have := abs_sub_abs_le_abs_sub t t₀
          linarith
        rw [Real.norm_eq_abs]
        unfold F'
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (qdot u.1 (Vt t)) ≤ Real.exp (MV + (|t₀| + 1) * MW) := by
          apply Real.exp_monotone
          rw [hdot]
          have h1 : qdot u.1 V ≤ MV := (abs_le.mp (hV_bdd u)).2
          have h2 : t * qdot u.1 W ≤ (|t₀| + 1) * MW :=
            (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul ht_abs (hW_bdd u) (abs_nonneg _) (by positivity))
          linarith
        exact mul_le_mul (mul_le_mul (hMg u) (hW_bdd u) (abs_nonneg _) hMg0) hexp
          (Real.exp_pos _).le (mul_nonneg hMg0 (Real.sqrt_nonneg _)))
      (integrable_const C)
      (Eventually.of_forall fun u t _ => by
        have hlin : HasDerivAt (fun s => qdot u.1 (Vt s)) (qdot u.1 W) t := by
          have heq : (fun s => qdot u.1 (Vt s)) = fun s => qdot u.1 V + s * qdot u.1 W :=
            funext fun s => hdot s u
          rw [heq]
          simpa using ((hasDerivAt_id t).mul_const (qdot u.1 W)).const_add (qdot u.1 V)
        have hmul := (hlin.exp).const_mul (g u)
        convert hmul using 1
        unfold F'; ring)
    exact h.2
  have hnum := hderiv_int hf
  have hden := hderiv_int (g := fun _ => (1 : ℝ)) continuous_const
  have hZ : (∫ u : SU2, (1 : ℝ) * Real.exp (qdot u.1 (Vt t₀)) ∂su2Haar) = su2Z (Vt t₀) := by
    unfold su2Z; simp
  have hZpos := su2Z_pos (Vt t₀)
  have hdiv := hnum.div hden (by rw [hZ]; exact hZpos.ne')
  have heq_f : (fun t => su2Expect (Vt t) f) =
      fun t => (∫ u : SU2, f u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) /
        (∫ u : SU2, 1 * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) := by
    funext t; unfold su2Expect su2Z; simp
  rw [heq_f]
  convert hdiv using 1
  have hcov : su2Expect (Vt t₀) (fun u => (f u - su2Expect (Vt t₀) f) *
      (qdot u.1 W - su2Expect (Vt t₀) (fun u => qdot u.1 W))) =
      su2Expect (Vt t₀) (fun u => f u * qdot u.1 W) -
      su2Expect (Vt t₀) f * su2Expect (Vt t₀) (fun u => qdot u.1 W) := by
    set mf := su2Expect (Vt t₀) f
    set mW := su2Expect (Vt t₀) (fun u => qdot u.1 W)
    have hsplit : (fun u => (f u - mf) * (qdot u.1 W - mW)) =
        fun u => ((f u * qdot u.1 W - mW * f u) - mf * qdot u.1 W) + mf * mW := by
      funext u; ring
    rw [hsplit,
      su2Expect_add (Vt t₀) (fun u => (f u * qdot u.1 W - mW * f u) - mf * qdot u.1 W) (fun _ => mf * mW)
        (((hf.mul (continuous_qdot_su2 W)).sub (continuous_const.mul hf)).sub
          (continuous_const.mul (continuous_qdot_su2 W))) continuous_const,
      su2Expect_sub (Vt t₀) (fun u => f u * qdot u.1 W - mW * f u) (fun u => mf * qdot u.1 W)
        ((hf.mul (continuous_qdot_su2 W)).sub (continuous_const.mul hf))
        (continuous_const.mul (continuous_qdot_su2 W)),
      su2Expect_sub (Vt t₀) (fun u => f u * qdot u.1 W) (fun u => mW * f u)
        (hf.mul (continuous_qdot_su2 W)) (continuous_const.mul hf),
      su2Expect_const_mul, su2Expect_const_mul, su2Expect_const]
    ring
  rw [hcov, hZ]
  unfold su2Expect
  simp only [one_mul]
  field_simp [hZpos.ne']

/-- The radial derivative of the mean is the variance and satisfies a Riccati equation. -/
theorem su2Mean_hasDerivAt_riccati {r : ℝ} (hr : 0 < r) :
    HasDerivAt su2Mean (su2Var (fun k => r * e0Vec k) (fun u => u.1 0)) r ∧
    su2Var (fun k => r * e0Vec k) (fun u => u.1 0) =
      1 - su2Mean r ^ 2 - 3 * su2Mean r / r := by
  have hcont0 : Continuous (fun u : SU2 => u.1 0) := continuous_su2_coord 0
  have hd := hasDerivAt_su2Expect_line (fun _ => 0) e0Vec hcont0 r
  dsimp only at hd
  have hline : (fun t => su2Expect (fun k => (0 : ℝ) + t * e0Vec k) (fun u => u.1 0)) = su2Mean := by
    funext t; unfold su2Mean; simp
  have hq : (fun u : SU2 => qdot u.1 e0Vec) = fun u => u.1 0 := by
    funext u; simpa using qdot_e0 u 1
  have hd' : HasDerivAt su2Mean (su2Var (fun k => r * e0Vec k) (fun u => u.1 0)) r := by
    rw [hline] at hd
    convert hd using 1
    simp only [zero_add, su2Var, sq]
    congr 1; funext u
    rw [show qdot u.1 e0Vec = u.1 0 from congrFun hq u, hq]
  refine ⟨hd', ?_⟩
  have hsd := su2_single_link_schwinger_dyson r e0Vec
  have hne0 : qnormSq e0Vec = 1 := by unfold qnormSq qdot e0Vec; simp
  have h1 : ∀ u : SU2, qdot u.1 e0Vec = u.1 0 := fun u => by simpa using qdot_e0 u 1
  have h2 : ∀ u : SU2, r * u.1 0 = qdot u.1 (fun k => r * e0Vec k) := fun u => by
    rw [qdot_e0]
  simp_rw [hne0, h1, h2] at hsd
  have hsd_div : r * su2Expect (fun k => r * e0Vec k) (fun u => 1 - u.1 0 ^ 2) = 3 * su2Mean r := by
    unfold su2Mean su2Expect
    rw [← mul_div_assoc, hsd, mul_div_assoc]
  rw [su2Expect_sub _ (fun _ => (1 : ℝ)) (fun u => u.1 0 ^ 2) continuous_const (hcont0.pow 2),
    su2Expect_const] at hsd_div
  have hu2 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 0 ^ 2) = 1 - 3 * su2Mean r / r := by
    have : 1 - su2Expect (fun k => r * e0Vec k) (fun u => u.1 0 ^ 2) = 3 * su2Mean r / r := by
      rw [eq_div_iff hr.ne', mul_comm]; exact hsd_div
    linarith
  rw [su2Var_eq_sub_sq _ hcont0, hu2]
  unfold su2Mean; ring

/-- Exact properties of the smooth Riccati lower barrier `su2RiccatiBarrier`:
for `r > 0`, `vBar² + 3 vBar / r = 3/4` and `HasDerivAt vBar (9 / (2 s (s + 3))) r` (`≤ 1/4`). -/
private lemma su2RiccatiBarrier_props {r : ℝ} (hr : 0 < r) :
    let s := Real.sqrt (3 * r ^ 2 + 9)
    su2RiccatiBarrier r ^ 2 + 3 * su2RiccatiBarrier r / r = 3 / 4 ∧
    HasDerivAt su2RiccatiBarrier (9 / (2 * s * (s + 3))) r ∧
    9 / (2 * s * (s + 3)) ≤ 1 / 4 := by
  intro s
  have hs_sq : s ^ 2 = 3 * r ^ 2 + 9 := Real.sq_sqrt (by positivity)
  have hs_ge : 3 ≤ s := by
    have : (3 : ℝ) ^ 2 ≤ 3 * r ^ 2 + 9 := by nlinarith
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr this
  have hs_pos : 0 < s := by linarith
  have hs3_pos : 0 < s + 3 := by linarith
  have hrat : su2RiccatiBarrier r = (s - 3) / (2 * r) := by
    unfold su2RiccatiBarrier
    field_simp [hr.ne', hs3_pos.ne']
    nlinarith [hs_sq]
  have halg : su2RiccatiBarrier r ^ 2 + 3 * su2RiccatiBarrier r / r = 3 / 4 := by
    rw [hrat]
    field_simp [hr.ne']
    nlinarith [hs_sq]
  have hderiv : HasDerivAt su2RiccatiBarrier (9 / (2 * s * (s + 3))) r := by
    have hs_deriv : HasDerivAt (fun x => Real.sqrt (3 * x ^ 2 + 9)) (3 * r / s) r := by
      have hinner : HasDerivAt (fun x => 3 * x ^ 2 + 9) (6 * r) r := by
        have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
          simpa using hasDerivAt_pow 2 r
        have h3 := (hpow.const_mul (3 : ℝ)).add_const (9 : ℝ)
        convert h3 using 1; ring
      have hsq := hinner.sqrt (by positivity : 3 * r ^ 2 + 9 ≠ 0)
      convert hsq using 1
      dsimp only [s]
      field_simp [hs_pos.ne']; ring
    have hden_deriv : HasDerivAt (fun x => 2 * (Real.sqrt (3 * x ^ 2 + 9) + 3))
        (6 * r / s) r := by
      have := (hs_deriv.add_const (3 : ℝ)).const_mul (2 : ℝ)
      convert this using 1; ring
    have hnum_deriv : HasDerivAt (fun x => 3 * x) 3 r := by
      simpa using (hasDerivAt_id r).const_mul (3 : ℝ)
    have hq := hnum_deriv.div hden_deriv (by positivity : 2 * (Real.sqrt (3 * r ^ 2 + 9) + 3) ≠ 0)
    have hfun : su2RiccatiBarrier =
        (fun x => 3 * x) / (fun x => 2 * (Real.sqrt (3 * x ^ 2 + 9) + 3)) := by
      funext x; rfl
    rw [hfun]
    convert hq using 1
    dsimp only [s]
    field_simp [hs_pos.ne', hs3_pos.ne']
    nlinarith [hs_sq]
  have hle : 9 / (2 * s * (s + 3)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hs_ge]
  exact ⟨halg, hderiv, hle⟩

private lemma su2Mean_zero : su2Mean 0 = 0 := by
  unfold su2Mean su2Expect su2Z
  have h0 : ∀ u : SU2, qdot u.1 (fun k => (0 : ℝ) * e0Vec k) = 0 := fun u => by
    rw [qdot_e0, zero_mul]
  simp_rw [h0, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, div_one]
  exact integral_su2Haar_normTrace

/-- Comparison with the lower barrier bounds the radial variance by `1/4`. -/
theorem su2_riccati_mean_lower_and_radial_var_le_quarter {r : ℝ} (hr : 0 ≤ r) :
    su2RiccatiBarrier r ≤ su2Mean r ∧
    su2Var (fun k => r * e0Vec k) (fun u => u.1 0) ≤ 1 / 4 := by
  have hcont0 : Continuous (fun u : SU2 => u.1 0) := continuous_su2_coord 0
  have hmean_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ su2Mean x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hxpos
    · rw [su2Mean_zero]
    · have hsd := su2_single_link_schwinger_dyson x e0Vec
      have hne0 : qnormSq e0Vec = 1 := by unfold qnormSq qdot e0Vec; simp
      have h1 : ∀ u : SU2, qdot u.1 e0Vec = u.1 0 := fun u => by simpa using qdot_e0 u 1
      have h2 : ∀ u : SU2, x * u.1 0 = qdot u.1 (fun k => x * e0Vec k) := fun u => by
        rw [qdot_e0]
      simp_rw [hne0, h1, h2] at hsd
      have hnn : 0 ≤ ∫ u : SU2, (1 - u.1 0 ^ 2) * Real.exp (qdot u.1 (fun k => x * e0Vec k)) ∂su2Haar := by
        apply integral_nonneg; intro u
        have hu1 : u.1 0 ^ 2 ≤ 1 := by
          have := qnormSq_su2 u; unfold qnormSq qdot at this; nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      unfold su2Mean su2Expect
      apply div_nonneg _ (su2Z_pos _).le
      nlinarith
  have hmean_ge : ∀ R : ℝ, 0 ≤ R → su2RiccatiBarrier R ≤ su2Mean R := by
    intro R hR
    rcases hR.eq_or_lt with rfl | hRpos
    · rw [su2Mean_zero]; unfold su2RiccatiBarrier; simp
    · by_contra hlt
      push Not at hlt
      let w : ℝ → ℝ := fun x => su2Mean x - su2RiccatiBarrier x
      have hw_cont : Continuous w := by
        have hm_cont : Continuous su2Mean := by
          rw [continuous_iff_continuousAt]
          intro x
          have hd := hasDerivAt_su2Expect_line (fun _ => 0) e0Vec hcont0 x
          dsimp only at hd
          have hline : (fun t => su2Expect (fun k => (0 : ℝ) + t * e0Vec k) (fun u => u.1 0)) = su2Mean := by
            funext t; unfold su2Mean; simp
          rw [hline] at hd
          exact hd.continuousAt
        have hb_cont : Continuous su2RiccatiBarrier := by
          unfold su2RiccatiBarrier
          refine (continuous_const.mul continuous_id).div ?_ (fun x => by
            have : 0 ≤ Real.sqrt (3 * x ^ 2 + 9) := Real.sqrt_nonneg _
            linarith)
          exact continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).add continuous_const)
        exact hm_cont.sub hb_cont
      obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr hR) hw_cont.continuousOn
      have hw0 : w 0 = 0 := by unfold w su2RiccatiBarrier; rw [su2Mean_zero]; simp
      have hwc_neg : w c < 0 := lt_of_le_of_lt (hc_min (right_mem_Icc.mpr hR)) (sub_neg.mpr hlt)
      have hc_pos : 0 < c := by
        rcases hc_mem.1.eq_or_lt with rfl | hpos
        · linarith
        · exact hpos
      -- Left derivative at c ∈ (0, R] must be ≤ 0 since c minimizes w on [0, R]
      have hprops := su2RiccatiBarrier_props hc_pos
      have hric := su2Mean_hasDerivAt_riccati hc_pos
      have hw_deriv : HasDerivAt w
          ((1 - su2Mean c ^ 2 - 3 * su2Mean c / c) -
            9 / (2 * Real.sqrt (3 * c ^ 2 + 9) * (Real.sqrt (3 * c ^ 2 + 9) + 3))) c := by
        have h1 := hric.1
        rw [hric.2] at h1
        exact h1.sub hprops.2.1
      have hw'_pos : 0 < (1 - su2Mean c ^ 2 - 3 * su2Mean c / c) -
          9 / (2 * Real.sqrt (3 * c ^ 2 + 9) * (Real.sqrt (3 * c ^ 2 + 9) + 3)) := by
        have hlt_c : su2Mean c < su2RiccatiBarrier c := sub_neg.mp hwc_neg
        have hnn_c : 0 ≤ su2Mean c := hmean_nn c hc_pos.le
        have hsq_lt : su2Mean c ^ 2 < su2RiccatiBarrier c ^ 2 := by nlinarith
        have hdiv_lt : 3 * su2Mean c / c < 3 * su2RiccatiBarrier c / c :=
          div_lt_div_of_pos_right (by linarith) hc_pos
        linarith [hprops.1, hprops.2.2]
      -- Contradict hc_min using positive derivative at c > 0
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hw_deriv).mono_left
        (nhdsWithin_mono 0 (show Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun x hx => ne_of_lt hx))
      have hev_pos := hslope.eventually (Ioi_mem_nhds hw'_pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
      obtain ⟨δ, hδ, hδ_prop⟩ := hev_pos
      let t : ℝ := -(min (δ / 2) (c / 2))
      have ht_neg : t < 0 := by unfold t; linarith [lt_min (half_pos hδ) (half_pos hc_pos)]
      have ht_dist : dist t (0 : ℝ) < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
        unfold t; linarith [min_le_left (δ / 2) (c / 2)]
      have hgt0 : 0 < t⁻¹ • (w (c + t) - w c) := hδ_prop ht_dist ht_neg
      rw [smul_eq_mul] at hgt0
      have hct_mem : c + t ∈ Icc 0 R := by
        constructor
        · unfold t; linarith [min_le_right (δ / 2) (c / 2)]
        · linarith [hc_mem.2]
      have hwc_le : 0 ≤ w (c + t) - w c := sub_nonneg.mpr (hc_min hct_mem)
      have hprod_le : t⁻¹ * (w (c + t) - w c) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) hwc_le
      linarith
  have hge := hmean_ge r hr
  refine ⟨hge, ?_⟩
  rcases hr.eq_or_lt with rfl | hrpos
  · -- At r = 0, exact Haar variance E_0[u_0^2] = 1/4 via cyclic coordinate symmetry
    rw [su2Var_eq_sub_sq _ hcont0]
    have hm0 : su2Expect (fun k => (0 : ℝ) * e0Vec k) (fun u => u.1 0) = 0 := su2Mean_zero
    rw [hm0, zero_pow (by norm_num), sub_zero]
    have h0 : ∀ u : SU2, qdot u.1 (fun k => (0 : ℝ) * e0Vec k) = 0 := fun u => by
      rw [qdot_e0, zero_mul]
    have hsym : ∀ i : Fin 3, ∫ u : SU2, u.1 i.succ ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := by
      intro i
      have htr := integral_su2Haar_mul_left (imagUnit i) (fun u : SU2 => u.1 0 ^ 2)
      rw [← htr]
      apply integral_congr_ae
      filter_upwards with u
      have hcoord : (imagUnit i * u).1 0 = -(u.1 i.succ) := by
        change SU2.qmul (imagUnit i).1 u.1 0 = -(u.1 i.succ)
        fin_cases i <;> simp [SU2.qmul, imagUnit]
      rw [hcoord, neg_sq]
    have hsum : (∫ u : SU2, u.1 0 ^ 2 ∂su2Haar) +
        (∫ u : SU2, u.1 1 ^ 2 ∂su2Haar) +
        (∫ u : SU2, u.1 2 ^ 2 ∂su2Haar) +
        (∫ u : SU2, u.1 3 ^ 2 ∂su2Haar) = 1 := by
      have hi (k : Fin 4) : Integrable (fun u : SU2 => u.1 k ^ 2) su2Haar :=
        su2_integrable_of_cont ((continuous_su2_coord k).pow 2)
      have h01 : Integrable (fun u : SU2 => u.1 0 ^ 2 + u.1 1 ^ 2) su2Haar := (hi 0).add (hi 1)
      have h012 : Integrable (fun u : SU2 => u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) su2Haar := h01.add (hi 2)
      rw [← integral_add (hi 0) (hi 1), ← integral_add h01 (hi 2), ← integral_add h012 (hi 3)]
      have hpt : (fun u : SU2 => u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2) = fun _ => (1 : ℝ) := by
        funext u; exact u.2
      rw [hpt, integral_const, probReal_univ, one_smul]
    have h1 : ∫ u : SU2, u.1 1 ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := hsym 0
    have h2 : ∫ u : SU2, u.1 2 ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := hsym 1
    have h3 : ∫ u : SU2, u.1 3 ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := hsym 2
    have hu0_sq : ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar = 1 / 4 := by linarith
    unfold su2Expect su2Z
    simp_rw [h0, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, div_one]
    linarith
  · rw [(su2Mean_hasDerivAt_riccati hrpos).2]
    have hprops := su2RiccatiBarrier_props hrpos
    have hnn : 0 ≤ su2RiccatiBarrier r := by
      unfold su2RiccatiBarrier; positivity
    have hsq : su2RiccatiBarrier r ^ 2 ≤ su2Mean r ^ 2 := by nlinarith
    have hdiv : 3 * su2RiccatiBarrier r / r ≤ 3 * su2Mean r / r :=
      div_le_div_of_nonneg_right (by linarith) hrpos.le
    linarith [hprops.1]

/-- Each transverse coordinate has second moment at most `1/4` in a radial field. -/
theorem su2_transverse_var_le_quarter {r : ℝ} (hr : 0 ≤ r) (i : Fin 3) :
    su2Expect (fun k => r * e0Vec k) (fun u => u.1 i.succ ^ 2) ≤ 1 / 4 := by
  have hcont0 : Continuous (fun u : SU2 => u.1 0) := continuous_su2_coord 0
  -- Cyclic unit quaternion c = (1 + i + j + k)/2 fixes u_0 and cycles (u_1, u_2, u_3)
  let c : SU2 := ⟨![1 / 2, 1 / 2, 1 / 2, 1 / 2], by norm_num⟩
  have hconj_coord : ∀ u : SU2,
      (c * u * c⁻¹).1 0 = u.1 0 ∧ (c * u * c⁻¹).1 1 = u.1 3 ∧
      (c * u * c⁻¹).1 2 = u.1 1 ∧ (c * u * c⁻¹).1 3 = u.1 2 := by
    intro u
    refine ⟨?_, ?_, ?_, ?_⟩
    · change SU2.qmul (SU2.qmul c.1 u.1) (SU2.qconj c.1) 0 = u.1 0
      simp [c, SU2.qmul, SU2.qconj]; ring
    · change SU2.qmul (SU2.qmul c.1 u.1) (SU2.qconj c.1) 1 = u.1 3
      simp [c, SU2.qmul, SU2.qconj]; ring
    · change SU2.qmul (SU2.qmul c.1 u.1) (SU2.qconj c.1) 2 = u.1 1
      simp [c, SU2.qmul, SU2.qconj]; ring
    · change SU2.qmul (SU2.qmul c.1 u.1) (SU2.qconj c.1) 3 = u.1 2
      simp [c, SU2.qmul, SU2.qconj]; ring
  have hconj_int : ∀ (f : SU2 → ℝ),
      ∫ u : SU2, f (c * u * c⁻¹) ∂su2Haar = ∫ u : SU2, f u ∂su2Haar := by
    intro f
    have h1 := integral_su2Haar_mul_left c (fun u => f (u * c⁻¹))
    have h2 := integral_su2Haar_mul_right c⁻¹ f
    simpa [mul_assoc] using h1.trans h2
  have h13 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 3 ^ 2) =
      su2Expect (fun k => r * e0Vec k) (fun u => u.1 1 ^ 2) := by
    unfold su2Expect; congr 1
    rw [← hconj_int (fun u => u.1 1 ^ 2 * Real.exp (qdot u.1 (fun k => r * e0Vec k)))]
    apply integral_congr_ae; filter_upwards with u
    rw [qdot_e0, qdot_e0, (hconj_coord u).1, (hconj_coord u).2.1]
  have h21 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 1 ^ 2) =
      su2Expect (fun k => r * e0Vec k) (fun u => u.1 2 ^ 2) := by
    unfold su2Expect; congr 1
    rw [← hconj_int (fun u => u.1 2 ^ 2 * Real.exp (qdot u.1 (fun k => r * e0Vec k)))]
    apply integral_congr_ae; filter_upwards with u
    rw [qdot_e0, qdot_e0, (hconj_coord u).1, (hconj_coord u).2.2.1]
  have hsum : su2Expect (fun k => r * e0Vec k) (fun u => u.1 1 ^ 2) +
      su2Expect (fun k => r * e0Vec k) (fun u => u.1 2 ^ 2) +
      su2Expect (fun k => r * e0Vec k) (fun u => u.1 3 ^ 2) =
      su2Expect (fun k => r * e0Vec k) (fun u => 1 - u.1 0 ^ 2) := by
    rw [← su2Expect_add _ (fun u => u.1 1 ^ 2) (fun u => u.1 2 ^ 2)
        ((continuous_su2_coord 1).pow 2) ((continuous_su2_coord 2).pow 2),
      ← su2Expect_add _ (fun u => u.1 1 ^ 2 + u.1 2 ^ 2) (fun u => u.1 3 ^ 2)
        (((continuous_su2_coord 1).pow 2).add ((continuous_su2_coord 2).pow 2))
        ((continuous_su2_coord 3).pow 2)]
    congr 1; funext u; linarith [u.2]
  have h3eq : 3 * su2Expect (fun k => r * e0Vec k) (fun u => u.1 i.succ ^ 2) =
      su2Expect (fun k => r * e0Vec k) (fun u => 1 - u.1 0 ^ 2) := by
    have hi_cases : i.succ = 1 ∨ i.succ = 2 ∨ i.succ = 3 := by fin_cases i <;> decide
    rcases hi_cases with h | h | h <;> rw [h] <;> linarith
  rcases hr.eq_or_lt with rfl | hrpos
  · -- At r = 0, E_0[u_0^2] = 1/4 so E_0[1 - u_0^2] = 3/4
    have h0 : ∀ u : SU2, qdot u.1 (fun k => (0 : ℝ) * e0Vec k) = 0 := fun u => by
      rw [qdot_e0, zero_mul]
    have hsym0 : ∀ j : Fin 3, ∫ u : SU2, u.1 j.succ ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := by
      intro j
      rw [← integral_su2Haar_mul_left (imagUnit j) (fun u : SU2 => u.1 0 ^ 2)]
      apply integral_congr_ae; filter_upwards with u
      have hc : (imagUnit j * u).1 0 = -(u.1 j.succ) := by
        change SU2.qmul (imagUnit j).1 u.1 0 = -(u.1 j.succ)
        fin_cases j <;> simp [SU2.qmul, imagUnit]
      rw [hc, neg_sq]
    have hsum0 : (∫ u : SU2, u.1 0 ^ 2 ∂su2Haar) + (∫ u : SU2, u.1 1 ^ 2 ∂su2Haar) +
        (∫ u : SU2, u.1 2 ^ 2 ∂su2Haar) + (∫ u : SU2, u.1 3 ^ 2 ∂su2Haar) = 1 := by
      have hi (k : Fin 4) : Integrable (fun u : SU2 => u.1 k ^ 2) su2Haar :=
        su2_integrable_of_cont ((continuous_su2_coord k).pow 2)
      have h01 : Integrable (fun u : SU2 => u.1 0 ^ 2 + u.1 1 ^ 2) su2Haar := (hi 0).add (hi 1)
      have h012 : Integrable (fun u : SU2 => u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) su2Haar := h01.add (hi 2)
      rw [← integral_add (hi 0) (hi 1), ← integral_add h01 (hi 2), ← integral_add h012 (hi 3)]
      have hpt : (fun u : SU2 => u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2) = fun _ => (1 : ℝ) := by
        funext u; exact u.2
      rw [hpt, integral_const, probReal_univ, one_smul]
    have h1_0 : ∫ u : SU2, u.1 1 ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := hsym0 0
    have h2_0 : ∫ u : SU2, u.1 2 ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := hsym0 1
    have h3_0 : ∫ u : SU2, u.1 3 ^ 2 ∂su2Haar = ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar := hsym0 2
    have hu0 : ∫ u : SU2, u.1 0 ^ 2 ∂su2Haar = 1 / 4 := by linarith
    have he1 : su2Expect (fun k => (0 : ℝ) * e0Vec k) (fun u => 1 - u.1 0 ^ 2) = 3 / 4 := by
      rw [su2Expect_sub _ (fun _ => (1 : ℝ)) (fun u => u.1 0 ^ 2) continuous_const (hcont0.pow 2),
        su2Expect_const]
      unfold su2Expect su2Z
      simp_rw [h0, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, div_one]
      linarith
    linarith
  · -- For r > 0: MVT gives su2Mean r ≤ r/4, and Schwinger–Dyson gives 3 * su2Expect (u_i^2) = 3 * su2Mean r / r
    have hm_le : su2Mean r ≤ r / 4 := by
      have hd_all : ∀ x : ℝ,
          HasDerivAt su2Mean (su2Var (fun k => x * e0Vec k) (fun u => u.1 0)) x := by
        intro x
        have hd := hasDerivAt_su2Expect_line (fun _ => 0) e0Vec hcont0 x
        dsimp only at hd
        have hline : (fun t => su2Expect (fun k => (0 : ℝ) + t * e0Vec k) (fun u => u.1 0)) = su2Mean := by
          funext t; unfold su2Mean; simp
        have hq : (fun u : SU2 => qdot u.1 e0Vec) = fun u => u.1 0 := by
          funext u; simpa using qdot_e0 u 1
        rw [hline] at hd
        convert hd using 1
        simp only [zero_add, su2Var, sq]
        congr 1; funext u
        rw [show qdot u.1 e0Vec = u.1 0 from congrFun hq u, hq]
      have hmono : MonotoneOn (fun x => x / 4 - su2Mean x) (Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact ((continuous_id.div_const 4).continuousOn).sub
            (fun x _ => (hd_all x).continuousAt.continuousWithinAt)
        · intro x _
          have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
            simpa using (hasDerivAt_id x).div_const (4 : ℝ)
          exact (h1.sub (hd_all x)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
            simpa using (hasDerivAt_id x).div_const (4 : ℝ)
          have hd_x : HasDerivAt (fun t => t / 4 - su2Mean t)
              (1 / 4 - su2Var (fun k => x * e0Vec k) (fun u => u.1 0)) x :=
            h1.sub (hd_all x)
          rw [hd_x.deriv]
          linarith [(su2_riccati_mean_lower_and_radial_var_le_quarter hx'.1).2]
      have h0r := hmono (left_mem_Icc.mpr hrpos.le) (right_mem_Icc.mpr hrpos.le) hrpos.le
      simp only [zero_div, su2Mean_zero, sub_self] at h0r
      linarith
    have hsd := su2_single_link_schwinger_dyson r e0Vec
    have hne0 : qnormSq e0Vec = 1 := by unfold qnormSq qdot e0Vec; simp
    have h1 : ∀ u : SU2, qdot u.1 e0Vec = u.1 0 := fun u => by simpa using qdot_e0 u 1
    have h2 : ∀ u : SU2, r * u.1 0 = qdot u.1 (fun k => r * e0Vec k) := fun u => by
      rw [qdot_e0]
    simp_rw [hne0, h1, h2] at hsd
    have hsd_div : r * su2Expect (fun k => r * e0Vec k) (fun u => 1 - u.1 0 ^ 2) = 3 * su2Mean r := by
      unfold su2Mean su2Expect
      rw [← mul_div_assoc, hsd, mul_div_assoc]
    have hprod : r * (3 * su2Expect (fun k => r * e0Vec k) (fun u => u.1 i.succ ^ 2)) ≤ r * (3 / 4) := by
      rw [h3eq, hsd_div]; linarith
    have hle34 := le_of_mul_le_mul_left hprod hrpos
    linarith

/-- The directional variance is at most one quarter of the squared direction norm. -/
theorem su2_boltzmann_directional_var_le_quarter (V w : Fin 4 → ℝ) :
    su2Var V (fun u => qdot u.1 w) ≤ (1 / 4 : ℝ) * qnormSq w := by
  -- First prove for V = r • e0Vec (r ≥ 0) and arbitrary w' : Fin 4 → ℝ
  have haxis : ∀ (r : ℝ), 0 ≤ r → ∀ (w' : Fin 4 → ℝ),
      su2Var (fun k => r * e0Vec k) (fun u => qdot u.1 w') ≤ (1 / 4 : ℝ) * qnormSq w' := by
    intro r hr w'
    -- Odd symmetries kill mean(u_a), E[u_0 u_a], and E[u_a u_b] (a ≠ b)
    have hinv_zero : ∀ i : Fin 3,
        su2Expect (fun k => r * e0Vec k) (fun u => u.1 i.succ) = 0 ∧
        su2Expect (fun k => r * e0Vec k) (fun u => u.1 0 * u.1 i.succ) = 0 := by
      intro i
      have hcoord : ∀ u : SU2, (u⁻¹).1 0 = u.1 0 ∧ (u⁻¹).1 i.succ = -(u.1 i.succ) := by
        intro u
        constructor
        · change (SU2.qconj u.1) 0 = u.1 0; simp [SU2.qconj]
        · change (SU2.qconj u.1) i.succ = -(u.1 i.succ); fin_cases i <;> simp [SU2.qconj]
      constructor
      · unfold su2Expect
        have heq : ∫ u : SU2, u.1 i.succ * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar =
            -(∫ u : SU2, u.1 i.succ * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) := by
          conv_lhs => rw [← integral_su2Haar_inv]
          rw [← integral_neg]
          apply integral_congr_ae; filter_upwards with u
          rw [qdot_e0, qdot_e0, (hcoord u).1, (hcoord u).2]; ring
        have h0 : ∫ u : SU2, u.1 i.succ * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar = 0 := by
          linarith
        rw [h0, zero_div]
      · unfold su2Expect
        have heq : ∫ u : SU2, (u.1 0 * u.1 i.succ) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar =
            -(∫ u : SU2, (u.1 0 * u.1 i.succ) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) := by
          conv_lhs => rw [← integral_su2Haar_inv]
          rw [← integral_neg]
          apply integral_congr_ae; filter_upwards with u
          rw [qdot_e0, qdot_e0, (hcoord u).1, (hcoord u).2]; ring
        have h0 : ∫ u : SU2, (u.1 0 * u.1 i.succ) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar = 0 := by
          linarith
        rw [h0, zero_div]
    have hcross_zero : ∀ i j : Fin 3, i ≠ j →
        su2Expect (fun k => r * e0Vec k) (fun u => u.1 i.succ * u.1 j.succ) = 0 := by
      intro i j hij
      let g : SU2 := imagUnit i
      have hconj : ∀ u : SU2,
          (g * u * g⁻¹).1 0 = u.1 0 ∧ (g * u * g⁻¹).1 i.succ = u.1 i.succ ∧
          (g * u * g⁻¹).1 j.succ = -(u.1 j.succ) := by
        intro u
        have h0 : (g * u * g⁻¹).1 0 = u.1 0 := by
          change SU2.qmul (SU2.qmul (imagUnit i).1 u.1) (SU2.qconj (imagUnit i).1) 0 = u.1 0
          fin_cases i <;> simp [SU2.qmul, SU2.qconj, imagUnit]
        have hi : (g * u * g⁻¹).1 i.succ = u.1 i.succ := by
          change SU2.qmul (SU2.qmul (imagUnit i).1 u.1) (SU2.qconj (imagUnit i).1) i.succ = u.1 i.succ
          fin_cases i <;> simp [SU2.qmul, SU2.qconj, imagUnit]
        have hj : (g * u * g⁻¹).1 j.succ = -(u.1 j.succ) := by
          change SU2.qmul (SU2.qmul (imagUnit i).1 u.1) (SU2.qconj (imagUnit i).1) j.succ = -(u.1 j.succ)
          fin_cases i <;> fin_cases j <;> simp_all [SU2.qmul, SU2.qconj, imagUnit]
        exact ⟨h0, hi, hj⟩
      unfold su2Expect
      have htr : ∀ (f : SU2 → ℝ), ∫ u : SU2, f (g * u * g⁻¹) ∂su2Haar = ∫ u : SU2, f u ∂su2Haar := by
        intro f
        simpa [mul_assoc] using (integral_su2Haar_mul_left g (fun u => f (u * g⁻¹))).trans
          (integral_su2Haar_mul_right g⁻¹ f)
      have heq : ∫ u : SU2, (u.1 i.succ * u.1 j.succ) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar =
          -(∫ u : SU2, (u.1 i.succ * u.1 j.succ) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) := by
        conv_lhs => rw [← htr]
        rw [← integral_neg]
        apply integral_congr_ae; filter_upwards with u
        rw [qdot_e0, qdot_e0, (hconj u).1, (hconj u).2.1, (hconj u).2.2]; ring
      have h0 : ∫ u : SU2, (u.1 i.succ * u.1 j.succ) * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar = 0 := by
        linarith
      rw [h0, zero_div]
    -- Expand mean and second moment of qdot u w'
    have hmean_w : su2Expect (fun k => r * e0Vec k) (fun u => qdot u.1 w') = w' 0 * su2Mean r := by
      have hexp : (fun u : SU2 => qdot u.1 w') =
          fun u => ((w' 0 * u.1 0 + w' 1 * u.1 1) + w' 2 * u.1 2) + w' 3 * u.1 3 := by
        funext u; unfold qdot; ring
      have hc0 := continuous_su2_coord 0
      have hc1 := continuous_su2_coord 1
      have hc2 := continuous_su2_coord 2
      have hc3 := continuous_su2_coord 3
      rw [hexp,
        su2Expect_add _ (fun u => (w' 0 * u.1 0 + w' 1 * u.1 1) + w' 2 * u.1 2) (fun u => w' 3 * u.1 3)
          (((continuous_const.mul hc0).add (continuous_const.mul hc1)).add (continuous_const.mul hc2))
          (continuous_const.mul hc3),
        su2Expect_add _ (fun u => w' 0 * u.1 0 + w' 1 * u.1 1) (fun u => w' 2 * u.1 2)
          ((continuous_const.mul hc0).add (continuous_const.mul hc1)) (continuous_const.mul hc2),
        su2Expect_add _ (fun u => w' 0 * u.1 0) (fun u => w' 1 * u.1 1)
          (continuous_const.mul hc0) (continuous_const.mul hc1),
        su2Expect_const_mul, su2Expect_const_mul, su2Expect_const_mul, su2Expect_const_mul]
      have hz1 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 1) = 0 := (hinv_zero 0).1
      have hz2 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 2) = 0 := (hinv_zero 1).1
      have hz3 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 3) = 0 := (hinv_zero 2).1
      rw [hz1, hz2, hz3]
      unfold su2Mean; ring
    have hvar_split : su2Var (fun k => r * e0Vec k) (fun u => qdot u.1 w') =
        w' 0 ^ 2 * su2Var (fun k => r * e0Vec k) (fun u => u.1 0) +
        w' 1 ^ 2 * su2Expect (fun k => r * e0Vec k) (fun u => u.1 1 ^ 2) +
        w' 2 ^ 2 * su2Expect (fun k => r * e0Vec k) (fun u => u.1 2 ^ 2) +
        w' 3 ^ 2 * su2Expect (fun k => r * e0Vec k) (fun u => u.1 3 ^ 2) := by
      rw [su2Var_eq_sub_sq _ (continuous_qdot_su2 w'), hmean_w,
        su2Var_eq_sub_sq _ (continuous_su2_coord 0)]
      have hsq : (fun u : SU2 => qdot u.1 w' ^ 2) =
          fun u =>
            ((((((((w' 0 ^ 2 * u.1 0 ^ 2 + w' 1 ^ 2 * u.1 1 ^ 2) + w' 2 ^ 2 * u.1 2 ^ 2) +
              w' 3 ^ 2 * u.1 3 ^ 2) +
              (2 * w' 0 * w' 1) * (u.1 0 * u.1 1)) +
              (2 * w' 0 * w' 2) * (u.1 0 * u.1 2)) +
              (2 * w' 0 * w' 3) * (u.1 0 * u.1 3)) +
              (2 * w' 1 * w' 2) * (u.1 1 * u.1 2)) +
              (2 * w' 1 * w' 3) * (u.1 1 * u.1 3)) +
              (2 * w' 2 * w' 3) * (u.1 2 * u.1 3) := by
        funext u; unfold qdot; ring
      have hcsq : ∀ (a : ℝ) (k : Fin 4), Continuous (fun u : SU2 => a * u.1 k ^ 2) :=
        fun a k => continuous_const.mul ((continuous_su2_coord k).pow 2)
      have hcm : ∀ (a : ℝ) (j k : Fin 4), Continuous (fun u : SU2 => a * (u.1 j * u.1 k)) :=
        fun a j k => continuous_const.mul ((continuous_su2_coord j).mul (continuous_su2_coord k))
      have hcadd : ∀ {a b : SU2 → ℝ}, Continuous a → Continuous b → Continuous (fun u => a u + b u) :=
        fun ha hb => ha.add hb
      have ht0 := hcsq (w' 0 ^ 2) 0
      have ht1 := hcadd ht0 (hcsq (w' 1 ^ 2) 1)
      have ht2 := hcadd ht1 (hcsq (w' 2 ^ 2) 2)
      have ht3 := hcadd ht2 (hcsq (w' 3 ^ 2) 3)
      have ht4 := hcadd ht3 (hcm (2 * w' 0 * w' 1) 0 1)
      have ht5 := hcadd ht4 (hcm (2 * w' 0 * w' 2) 0 2)
      have ht6 := hcadd ht5 (hcm (2 * w' 0 * w' 3) 0 3)
      have ht7 := hcadd ht6 (hcm (2 * w' 1 * w' 2) 1 2)
      have ht8 := hcadd ht7 (hcm (2 * w' 1 * w' 3) 1 3)
      rw [hsq]
      rw [su2Expect_add _ _ (fun u => (2 * w' 2 * w' 3) * (u.1 2 * u.1 3)) ht8 (hcm (2 * w' 2 * w' 3) 2 3)]
      rw [su2Expect_add _ _ (fun u => (2 * w' 1 * w' 3) * (u.1 1 * u.1 3)) ht7 (hcm (2 * w' 1 * w' 3) 1 3)]
      rw [su2Expect_add _ _ (fun u => (2 * w' 1 * w' 2) * (u.1 1 * u.1 2)) ht6 (hcm (2 * w' 1 * w' 2) 1 2)]
      rw [su2Expect_add _ _ (fun u => (2 * w' 0 * w' 3) * (u.1 0 * u.1 3)) ht5 (hcm (2 * w' 0 * w' 3) 0 3)]
      rw [su2Expect_add _ _ (fun u => (2 * w' 0 * w' 2) * (u.1 0 * u.1 2)) ht4 (hcm (2 * w' 0 * w' 2) 0 2)]
      rw [su2Expect_add _ _ (fun u => (2 * w' 0 * w' 1) * (u.1 0 * u.1 1)) ht3 (hcm (2 * w' 0 * w' 1) 0 1)]
      rw [su2Expect_add _ _ (fun u => w' 3 ^ 2 * u.1 3 ^ 2) ht2 (hcsq (w' 3 ^ 2) 3)]
      rw [su2Expect_add _ _ (fun u => w' 2 ^ 2 * u.1 2 ^ 2) ht1 (hcsq (w' 2 ^ 2) 2)]
      rw [su2Expect_add _ (fun u => w' 0 ^ 2 * u.1 0 ^ 2) (fun u => w' 1 ^ 2 * u.1 1 ^ 2) ht0 (hcsq (w' 1 ^ 2) 1)]
      simp_rw [su2Expect_const_mul]
      have h01 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 0 * u.1 1) = 0 := (hinv_zero 0).2
      have h02 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 0 * u.1 2) = 0 := (hinv_zero 1).2
      have h03 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 0 * u.1 3) = 0 := (hinv_zero 2).2
      have h12 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 1 * u.1 2) = 0 := hcross_zero 0 1 (by decide)
      have h13 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 1 * u.1 3) = 0 := hcross_zero 0 2 (by decide)
      have h23 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 2 * u.1 3) = 0 := hcross_zero 1 2 (by decide)
      rw [h01, h02, h03, h12, h13, h23]
      unfold su2Mean; ring
    rw [hvar_split]
    have h0 := (su2_riccati_mean_lower_and_radial_var_le_quarter hr).2
    have h1 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 1 ^ 2) ≤ 1 / 4 := su2_transverse_var_le_quarter hr 0
    have h2 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 2 ^ 2) ≤ 1 / 4 := su2_transverse_var_le_quarter hr 1
    have h3 : su2Expect (fun k => r * e0Vec k) (fun u => u.1 3 ^ 2) ≤ 1 / 4 := su2_transverse_var_le_quarter hr 2
    have hqn : qnormSq w' = w' 0 ^ 2 + w' 1 ^ 2 + w' 2 ^ 2 + w' 3 ^ 2 := by
      unfold qnormSq qdot; ring
    rw [hqn]
    nlinarith [sq_nonneg (w' 0), sq_nonneg (w' 1), sq_nonneg (w' 2), sq_nonneg (w' 3)]
  -- General V ∈ ℝ⁴: rotate V to r • e0Vec via right-Haar invariance
  rcases (qnormSq_nonneg V).eq_or_lt with hV0 | hVpos
  · have hVz : V = fun k => (0 : ℝ) * e0Vec k := by
      funext k
      have hsum : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = 0 := by
        have := hV0.symm; unfold qnormSq qdot at this; linarith
      fin_cases k <;> simp <;> nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
    rw [hVz]
    exact haxis 0 le_rfl w
  · set r : ℝ := Real.sqrt (qnormSq V)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hVpos
    have hr_sq : r ^ 2 = qnormSq V := Real.sq_sqrt hVpos.le
    let a : SU2 := ⟨fun k => V k / r, by
      have : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = r ^ 2 := by
        unfold qnormSq qdot at hr_sq; linarith
      field_simp [hr_pos.ne']; linarith⟩
    let w' : Fin 4 → ℝ := SU2.qmul w (SU2.qconj a.1)
    have hqdot_rot : ∀ u : SU2,
        qdot (u * a).1 V = qdot u.1 (fun k => r * e0Vec k) ∧
        qdot (u * a).1 w = qdot u.1 w' := by
      intro u
      have hVa : ∀ k : Fin 4, V k = r * a.1 k := fun k => by
        change V k = r * (V k / r); field_simp [hr_pos.ne']
      constructor
      · rw [qdot_e0]
        change qdot (SU2.qmul u.1 a.1) V = r * u.1 0
        unfold qdot
        rw [hVa 0, hVa 1, hVa 2, hVa 3]
        have ha1 := a.2
        simp only [SU2.qmul]
        calc (u.1 0 * a.1 0 - u.1 1 * a.1 1 - u.1 2 * a.1 2 - u.1 3 * a.1 3) * (r * a.1 0) +
            (u.1 0 * a.1 1 + u.1 1 * a.1 0 + u.1 2 * a.1 3 - u.1 3 * a.1 2) * (r * a.1 1) +
            (u.1 0 * a.1 2 - u.1 1 * a.1 3 + u.1 2 * a.1 0 + u.1 3 * a.1 1) * (r * a.1 2) +
            (u.1 0 * a.1 3 + u.1 1 * a.1 2 - u.1 2 * a.1 1 + u.1 3 * a.1 0) * (r * a.1 3)
            = r * u.1 0 * (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) := by ring
          _ = r * u.1 0 := by rw [ha1, mul_one]
      · change qdot (SU2.qmul u.1 a.1) w = qdot u.1 (SU2.qmul w (SU2.qconj a.1))
        unfold qdot; simp [SU2.qmul, SU2.qconj]; ring
    have hw'_norm : qnormSq w' = qnormSq w := by
      unfold w' qnormSq qdot
      have ha1 := a.2
      simp only [SU2.qmul, SU2.qconj]
      nlinarith [ha1]
    have hZ_rot : su2Z V = su2Z (fun k => r * e0Vec k) := by
      unfold su2Z
      rw [← integral_su2Haar_mul_right a]
      apply integral_congr_ae; filter_upwards with u
      rw [(hqdot_rot u).1]
    have hexp_rot : ∀ (g : ℝ → ℝ),
        su2Expect V (fun u => g (qdot u.1 w)) =
        su2Expect (fun k => r * e0Vec k) (fun u => g (qdot u.1 w')) := by
      intro g
      unfold su2Expect
      rw [hZ_rot]; congr 1
      rw [← integral_su2Haar_mul_right a]
      apply integral_congr_ae; filter_upwards with u
      rw [(hqdot_rot u).1, (hqdot_rot u).2]
    have hvar_rot : su2Var V (fun u => qdot u.1 w) =
        su2Var (fun k => r * e0Vec k) (fun u => qdot u.1 w') := by
      unfold su2Var
      have hm := hexp_rot id
      dsimp only [id] at hm
      rw [hm]
      exact hexp_rot (fun x => (x - su2Expect (fun k => r * e0Vec k) (fun u => qdot u.1 w')) ^ 2)
    rw [hvar_rot, ← hw'_norm]
    exact haxis r hr_pos.le w'

/-- For continuous tests in `[0,1]`, the change in expectation is at most one
quarter of the Euclidean distance between the two fields. -/
theorem su2_boltzmann_tv_lipschitz_quarter (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} (hf : Continuous f) (h01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    |su2Expect V' f - su2Expect V f| ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V)) := by
  let W : Fin 4 → ℝ := V' - V
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
  let g : ℝ → ℝ := fun t => su2Expect (Vt t) f
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun u => qdot u.1 W)))‖ ≤
      (1 / 4 : ℝ) * Real.sqrt (qnormSq W) := by
    intro t _
    rw [Real.norm_eq_abs]
    have hcs := su2_cauchy_schwarz (Vt t)
      (fun u => f u - su2Expect (Vt t) f)
      (fun u => qdot u.1 W - su2Expect (Vt t) (fun u => qdot u.1 W))
      (hf.sub continuous_const) ((continuous_qdot_su2 W).sub continuous_const)
    -- Popoviciu on [0, 1]: su2Var (Vt t) f ≤ 1/4
    have hpop : su2Var (Vt t) f ≤ 1 / 4 := by
      have h1 : su2Var (Vt t) f = su2Expect (Vt t) (fun u => (f u - 1 / 2) ^ 2) -
          (su2Expect (Vt t) f - 1 / 2) ^ 2 := by
        rw [su2Var_eq_sub_sq _ hf]
        have hexp : (fun u => (f u - 1 / 2) ^ 2) = fun u => (f u ^ 2 - f u) + (1 / 4 : ℝ) := by
          funext u; ring
        rw [hexp, su2Expect_add _ (fun u => f u ^ 2 - f u) (fun _ => (1 / 4 : ℝ))
            ((hf.pow 2).sub hf) continuous_const,
          su2Expect_sub _ (fun u => f u ^ 2) f (hf.pow 2) hf, su2Expect_const]
        ring
      have hle : su2Expect (Vt t) (fun u => (f u - 1 / 2) ^ 2) ≤ 1 / 4 := by
        have := su2Expect_mono (Vt t) (fun u => (f u - 1 / 2) ^ 2) (fun _ => (1 / 4 : ℝ))
          ((hf.sub continuous_const).pow 2) continuous_const (fun u => by
            have hu := h01 u; nlinarith)
        rwa [su2Expect_const] at this
      linarith [sq_nonneg (su2Expect (Vt t) f - 1 / 2)]
    have hvarW := su2_boltzmann_directional_var_le_quarter (Vt t) W
    have hsq_le : (su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun u => qdot u.1 W)))) ^ 2 ≤
        ((1 / 4 : ℝ) * Real.sqrt (qnormSq W)) ^ 2 := by
      have hnn2 : 0 ≤ su2Var (Vt t) (fun u => qdot u.1 W) := su2Expect_nonneg _ (fun u => sq_nonneg _)
      have hprod : su2Var (Vt t) f * su2Var (Vt t) (fun u => qdot u.1 W) ≤
          (1 / 4 : ℝ) * ((1 / 4 : ℝ) * qnormSq W) :=
        mul_le_mul hpop hvarW hnn2 (by norm_num)
      have hrhs : ((1 / 4 : ℝ) * Real.sqrt (qnormSq W)) ^ 2 =
          (1 / 4 : ℝ) * ((1 / 4 : ℝ) * qnormSq W) := by
        rw [mul_pow, Real.sq_sqrt (qnormSq_nonneg W)]; ring
      rw [hrhs]
      exact hcs.trans hprod
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (qnormSq W))] at habs
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (C := (1 / 4 : ℝ) * Real.sqrt (qnormSq W))
    (fun t _ => (hasDerivAt_su2Expect_line V W hf t).hasDerivWithinAt)
    hbound (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = su2Expect V f := by
    unfold g Vt; congr 1; funext k; simp
  have hg1 : g 1 = su2Expect V' f := by
    unfold g Vt W; congr 1; funext k; simp
  rw [hg1, hg0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Replacing one unit staple changes the field by at most `2 |β|`.
For 18 or 14 contributions of this size, the respective row tests hold
when `0 < |β| < 1/9` or `0 < |β| < 1/7`. -/
theorem su2_4d_wilson_dobrushin_one_ninth (β : ℝ) (S_rest : Fin 4 → ℝ) (S₁ S₂ : SU2)
    {f : SU2 → ℝ} (hf : Continuous f) (h01 : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    let V₁ : Fin 4 → ℝ := fun k => β * (S_rest k + S₁.1 k)
    let V₂ : Fin 4 → ℝ := fun k => β * (S_rest k + S₂.1 k)
    |su2Expect V₂ f - su2Expect V₁ f| ≤ |β| / 2 ∧
    (0 < |β| → |β| < 1 / 9 → (18 : ℝ) * (|β| / 2) < 1 ∧ 0 < -Real.log (9 * |β|)) ∧
    (0 < |β| → |β| < 1 / 7 → (14 : ℝ) * (|β| / 2) < 1 ∧ 0 < -Real.log (7 * |β|)) := by
  intro V₁ V₂
  have hdiff_sq : qnormSq (V₂ - V₁) ≤ (2 * |β|) ^ 2 := by
    have heq : qnormSq (V₂ - V₁) = β ^ 2 * qnormSq (S₂.1 - S₁.1) := by
      unfold V₁ V₂ qnormSq qdot; simp only [Pi.sub_apply]; ring
    have hchord : qnormSq (S₂.1 - S₁.1) ≤ 4 := by
      have h1 := qnormSq_su2 S₁
      have h2 := qnormSq_su2 S₂
      have hcs := qdot_sq_le S₂.1 S₁.1
      rw [h1, h2, mul_one] at hcs
      have hge : -1 ≤ qdot S₂.1 S₁.1 := by nlinarith
      have hexp : qnormSq (S₂.1 - S₁.1) = qnormSq S₂.1 + qnormSq S₁.1 - 2 * qdot S₂.1 S₁.1 := by
        unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
      rw [hexp, h1, h2]; linarith
    rw [heq, mul_pow, sq_abs]
    nlinarith [sq_nonneg β]
  have hsqrt : Real.sqrt (qnormSq (V₂ - V₁)) ≤ 2 * |β| := by
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hdiff_sq⟩
  have htv := (su2_boltzmann_tv_lipschitz_quarter V₁ V₂ hf h01).trans
    (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
  refine ⟨by linarith, ?_, ?_⟩
  · intro hpos hlt
    exact ⟨by linarith, by rw [neg_pos]; exact Real.log_neg (by positivity) (by linarith)⟩
  · intro hpos hlt
    exact ⟨by linarith, by rw [neg_pos]; exact Real.log_neg (by positivity) (by linarith)⟩

/-! ## Part 2. Two-dimensional covariant Laplacian and a paired spin estimate -/

/-- Forward hop `+e₁` on the periodic `L × L` torus. -/
def hopP1 {L : ℕ} (hL : 0 < L) (x : Fin L × Fin L) : Fin L × Fin L :=
  (⟨((x.1 : ℕ) + 1) % L, Nat.mod_lt _ hL⟩, x.2)

/-- Backward hop `-e₁` on the periodic `L × L` torus. -/
def hopM1 {L : ℕ} (hL : 0 < L) (x : Fin L × Fin L) : Fin L × Fin L :=
  (⟨((x.1 : ℕ) + (L - 1)) % L, Nat.mod_lt _ hL⟩, x.2)

/-- Forward hop `+e₂` on the periodic `L × L` torus. -/
def hopP2 {L : ℕ} (hL : 0 < L) (x : Fin L × Fin L) : Fin L × Fin L :=
  (x.1, ⟨((x.2 : ℕ) + 1) % L, Nat.mod_lt _ hL⟩)

/-- Backward hop `-e₂` on the periodic `L × L` torus. -/
def hopM2 {L : ℕ} (hL : 0 < L) (x : Fin L × Fin L) : Fin L × Fin L :=
  (x.1, ⟨((x.2 : ℕ) + (L - 1)) % L, Nat.mod_lt _ hL⟩)

/-- Covariant lattice Laplacian on a periodic `L × L` torus with complex link fields. -/
def covLap2D {L : ℕ} (hL : 0 < L) (U₁ U₂ : Fin L × Fin L → ℂ) :
    Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  Matrix.of fun x y =>
    (if y = x then (4 : ℂ) else 0)
    - (if y = hopP1 hL x then U₁ x else 0)
    - (if y = hopM1 hL x then star (U₁ (hopM1 hL x)) else 0)
    - (if y = hopP2 hL x then U₂ x else 0)
    - (if y = hopM2 hL x then star (U₂ (hopM2 hL x)) else 0)

private lemma hop1_equiv {L : ℕ} (hL : 0 < L) (x y : Fin L × Fin L) :
    y = hopP1 hL x ↔ x = hopM1 hL y := by
  constructor
  · rintro rfl
    ext
    · simp only [hopM1, hopP1, Nat.mod_add_mod]
      rw [show (x.1 : ℕ) + 1 + (L - 1) = (x.1 : ℕ) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt x.1.isLt]
    · rfl
  · rintro rfl
    ext
    · simp only [hopM1, hopP1, Nat.mod_add_mod]
      rw [show (y.1 : ℕ) + (L - 1) + 1 = (y.1 : ℕ) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt y.1.isLt]
    · rfl

private lemma hop2_equiv {L : ℕ} (hL : 0 < L) (x y : Fin L × Fin L) :
    y = hopP2 hL x ↔ x = hopM2 hL y := by
  constructor
  · rintro rfl
    ext
    · rfl
    · simp only [hopM2, hopP2, Nat.mod_add_mod]
      rw [show (x.2 : ℕ) + 1 + (L - 1) = (x.2 : ℕ) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt x.2.isLt]
  · rintro rfl
    ext
    · rfl
    · simp only [hopM2, hopP2, Nat.mod_add_mod]
      rw [show (y.2 : ℕ) + (L - 1) + 1 = (y.2 : ℕ) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt y.2.isLt]

private lemma hop_five_distinct {L : ℕ} (hL : 3 ≤ L) (x : Fin L × Fin L) :
    let h0 : 0 < L := by omega
    hopP1 h0 x ≠ x ∧ hopM1 h0 x ≠ x ∧ hopP2 h0 x ≠ x ∧ hopM2 h0 x ≠ x ∧
    hopP1 h0 x ≠ hopM1 h0 x ∧ hopP2 h0 x ≠ hopM2 h0 x ∧
    hopP1 h0 x ≠ hopP2 h0 x ∧ hopP1 h0 x ≠ hopM2 h0 x ∧
    hopM1 h0 x ≠ hopP2 h0 x ∧ hopM1 h0 x ≠ hopM2 h0 x := by
  intro h0
  have hmod1 : ∀ a : ℕ, a < L → (a + 1) % L ≠ a := by
    intro a ha heq
    rcases (lt_or_eq_of_le (Nat.succ_le_of_lt ha)) with hlt | heq'
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have ha1 : a + 1 = L := heq'
      rw [ha1, Nat.mod_self] at heq; omega
  have hmodm1 : ∀ a : ℕ, a < L → (a + (L - 1)) % L ≠ a := by
    intro a ha heq
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at heq
      rw [Nat.mod_eq_of_lt (by omega : L - 1 < L)] at heq; omega
    · rw [show a + (L - 1) = (a - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a - 1 < L)] at heq; omega
  have hmodpm : ∀ a : ℕ, a < L → (a + 1) % L ≠ (a + (L - 1)) % L := by
    intro a ha heq
    have hdiff : ((a + 1) + 1) % L = a % L := by
      have := congrArg (fun z => (z + 1) % L) heq
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show a + (L - 1) + 1 = a + L by omega,
        Nat.add_mod_right] at this
      exact this
    rw [Nat.mod_eq_of_lt ha] at hdiff
    by_cases hlt : a + 2 < L
    · rw [show a + 1 + 1 = a + 2 by omega, Nat.mod_eq_of_lt hlt] at hdiff; omega
    · rw [show a + 1 + 1 = (a + 2 - L) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a + 2 - L < L)] at hdiff; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hmod1 x.1 x.1.isLt (congrArg (fun p => (p.1 : ℕ)) h)
  · intro h; exact hmodm1 x.1 x.1.isLt (congrArg (fun p => (p.1 : ℕ)) h)
  · intro h; exact hmod1 x.2 x.2.isLt (congrArg (fun p => (p.2 : ℕ)) h)
  · intro h; exact hmodm1 x.2 x.2.isLt (congrArg (fun p => (p.2 : ℕ)) h)
  · intro h; exact hmodpm x.1 x.1.isLt (congrArg (fun p => (p.1 : ℕ)) h)
  · intro h; exact hmodpm x.2 x.2.isLt (congrArg (fun p => (p.2 : ℕ)) h)
  · intro h; exact hmod1 x.1 x.1.isLt (congrArg (fun p => (p.1 : ℕ)) h)
  · intro h; exact hmod1 x.1 x.1.isLt (congrArg (fun p => (p.1 : ℕ)) h)
  · intro h; exact hmodm1 x.1 x.1.isLt (congrArg (fun p => (p.1 : ℕ)) h)
  · intro h; exact hmodm1 x.1 x.1.isLt (congrArg (fun p => (p.1 : ℕ)) h)

/-- With unitary links, the Laplacian is Hermitian and its quadratic
form is a sum of squared covariant differences. -/
theorem covLap2D_hermitian_and_psd {L : ℕ} (hL : 3 ≤ L)
    (U₁ U₂ : Fin L × Fin L → ℂ) (hU₁ : ∀ x, star (U₁ x) * U₁ x = 1)
    (hU₂ : ∀ x, star (U₂ x) * U₂ x = 1) :
    let h0 : 0 < L := by omega
    (covLap2D h0 U₁ U₂)ᴴ = covLap2D h0 U₁ U₂ ∧
    ∀ v : Fin L × Fin L → ℂ,
      (star v ⬝ᵥ (covLap2D h0 U₁ U₂).mulVec v).re =
        ∑ x : Fin L × Fin L, (‖U₁ x * v (hopP1 h0 x) - v x‖ ^ 2 +
          ‖U₂ x * v (hopP2 h0 x) - v x‖ ^ 2) := by
  intro h0
  constructor
  · ext x y
    simp only [covLap2D, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub]
    have h4 : star (if x = y then (4 : ℂ) else 0) = if y = x then (4 : ℂ) else 0 := by
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    have hp1 : star (if x = hopP1 h0 y then U₁ y else 0) =
        if y = hopM1 h0 x then star (U₁ (hopM1 h0 x)) else 0 := by
      by_cases h : x = hopP1 h0 y
      · subst h
        have hy : hopM1 h0 (hopP1 h0 y) = y := ((hop1_equiv h0 y (hopP1 h0 y)).mp rfl).symm
        rw [hy]
        simp only [↓reduceIte]
      · have h' : y ≠ hopM1 h0 x := fun hy => h ((hop1_equiv h0 y x).mpr hy)
        simp [h, h']
    have hm1 : star (if x = hopM1 h0 y then star (U₁ (hopM1 h0 y)) else 0) =
        if y = hopP1 h0 x then U₁ x else 0 := by
      by_cases h : y = hopP1 h0 x
      · subst h
        have hx : hopM1 h0 (hopP1 h0 x) = x := ((hop1_equiv h0 x (hopP1 h0 x)).mp rfl).symm
        rw [hx]
        simp only [↓reduceIte, star_star]
      · have h' : x ≠ hopM1 h0 y := fun hx => h ((hop1_equiv h0 x y).mpr hx)
        simp [h, h']
    have hp2 : star (if x = hopP2 h0 y then U₂ y else 0) =
        if y = hopM2 h0 x then star (U₂ (hopM2 h0 x)) else 0 := by
      by_cases h : x = hopP2 h0 y
      · subst h
        have hy : hopM2 h0 (hopP2 h0 y) = y := ((hop2_equiv h0 y (hopP2 h0 y)).mp rfl).symm
        rw [hy]
        simp only [↓reduceIte]
      · have h' : y ≠ hopM2 h0 x := fun hy => h ((hop2_equiv h0 y x).mpr hy)
        simp [h, h']
    have hm2 : star (if x = hopM2 h0 y then star (U₂ (hopM2 h0 y)) else 0) =
        if y = hopP2 h0 x then U₂ x else 0 := by
      by_cases h : y = hopP2 h0 x
      · subst h
        have hx : hopM2 h0 (hopP2 h0 x) = x := ((hop2_equiv h0 x (hopP2 h0 x)).mp rfl).symm
        rw [hx]
        simp only [↓reduceIte, star_star]
      · have h' : x ≠ hopM2 h0 y := fun hx => h ((hop2_equiv h0 x y).mpr hx)
        simp [h, h']
    rw [h4, hp1, hm1, hp2, hm2]
    ring
  · intro v
    -- Compute star v ⬝ᵥ (covLap2D.mulVec v) explicitly via hop bijections
    have hmul : ∀ x : Fin L × Fin L,
        ((covLap2D h0 U₁ U₂).mulVec v) x =
        4 * v x - U₁ x * v (hopP1 h0 x) - star (U₁ (hopM1 h0 x)) * v (hopM1 h0 x) -
        U₂ x * v (hopP2 h0 x) - star (U₂ (hopM2 h0 x)) * v (hopM2 h0 x) := by
      intro x
      simp only [Matrix.mulVec, dotProduct, covLap2D, Matrix.of_apply]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdot : star v ⬝ᵥ (covLap2D h0 U₁ U₂).mulVec v =
        ∑ x : Fin L × Fin L,
          (star (U₁ x * v (hopP1 h0 x) - v x) * (U₁ x * v (hopP1 h0 x) - v x) +
           star (U₂ x * v (hopP2 h0 x) - v x) * (U₂ x * v (hopP2 h0 x) - v x)) := by
      let e1 : (Fin L × Fin L) ≃ (Fin L × Fin L) :=
        { toFun := hopP1 h0, invFun := hopM1 h0,
          left_inv := fun x => ((hop1_equiv h0 x (hopP1 h0 x)).mp rfl).symm,
          right_inv := fun y => ((hop1_equiv h0 (hopM1 h0 y) y).mpr rfl).symm }
      let e2 : (Fin L × Fin L) ≃ (Fin L × Fin L) :=
        { toFun := hopP2 h0, invFun := hopM2 h0,
          left_inv := fun x => ((hop2_equiv h0 x (hopP2 h0 x)).mp rfl).symm,
          right_inv := fun y => ((hop2_equiv h0 (hopM2 h0 y) y).mpr rfl).symm }
      have hre1 : ∑ x : Fin L × Fin L, star (v x) * (star (U₁ (hopM1 h0 x)) * v (hopM1 h0 x)) =
          ∑ x : Fin L × Fin L, star (v (hopP1 h0 x)) * (star (U₁ x) * v x) := by
        rw [← Equiv.sum_comp e1]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : hopM1 h0 (hopP1 h0 x) = x := e1.left_inv x
        change star (v (hopP1 h0 x)) * (star (U₁ (hopM1 h0 (hopP1 h0 x))) * v (hopM1 h0 (hopP1 h0 x))) = _
        rw [hx]
      have hre2 : ∑ x : Fin L × Fin L, star (v x) * (star (U₂ (hopM2 h0 x)) * v (hopM2 h0 x)) =
          ∑ x : Fin L × Fin L, star (v (hopP2 h0 x)) * (star (U₂ x) * v x) := by
        rw [← Equiv.sum_comp e2]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : hopM2 h0 (hopP2 h0 x) = x := e2.left_inv x
        change star (v (hopP2 h0 x)) * (star (U₂ (hopM2 h0 (hopP2 h0 x))) * v (hopM2 h0 (hopP2 h0 x))) = _
        rw [hx]
      have hsq1 : ∑ x : Fin L × Fin L, star (v (hopP1 h0 x)) * v (hopP1 h0 x) =
          ∑ x : Fin L × Fin L, star (v x) * v x :=
        Equiv.sum_comp e1 (fun x => star (v x) * v x)
      have hsq2 : ∑ x : Fin L × Fin L, star (v (hopP2 h0 x)) * v (hopP2 h0 x) =
          ∑ x : Fin L × Fin L, star (v x) * v x :=
        Equiv.sum_comp e2 (fun x => star (v x) * v x)
      have hLHS : star v ⬝ᵥ (covLap2D h0 U₁ U₂).mulVec v =
          4 * ∑ x, star (v x) * v x -
          ∑ x, star (v x) * (U₁ x * v (hopP1 h0 x)) -
          ∑ x, star (v (hopP1 h0 x)) * (star (U₁ x) * v x) -
          ∑ x, star (v x) * (U₂ x * v (hopP2 h0 x)) -
          ∑ x, star (v (hopP2 h0 x)) * (star (U₂ x) * v x) := by
        simp only [dotProduct, Pi.star_apply, hmul]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (star (v _)) (4 : ℂ),
          mul_assoc, ← Finset.mul_sum]
        rw [hre1, hre2]
      have hRHS : ∑ x : Fin L × Fin L,
          (star (U₁ x * v (hopP1 h0 x) - v x) * (U₁ x * v (hopP1 h0 x) - v x) +
           star (U₂ x * v (hopP2 h0 x) - v x) * (U₂ x * v (hopP2 h0 x) - v x)) =
          2 * ∑ x, star (v x) * v x +
          ∑ x, star (v (hopP1 h0 x)) * v (hopP1 h0 x) +
          ∑ x, star (v (hopP2 h0 x)) * v (hopP2 h0 x) -
          ∑ x, star (v x) * (U₁ x * v (hopP1 h0 x)) -
          ∑ x, star (v (hopP1 h0 x)) * (star (U₁ x) * v x) -
          ∑ x, star (v x) * (U₂ x * v (hopP2 h0 x)) -
          ∑ x, star (v (hopP2 h0 x)) * (star (U₂ x) * v x) := by
        have hterm : ∀ x,
            star (U₁ x * v (hopP1 h0 x) - v x) * (U₁ x * v (hopP1 h0 x) - v x) +
            star (U₂ x * v (hopP2 h0 x) - v x) * (U₂ x * v (hopP2 h0 x) - v x) =
            2 * (star (v x) * v x) +
            star (v (hopP1 h0 x)) * v (hopP1 h0 x) +
            star (v (hopP2 h0 x)) * v (hopP2 h0 x) -
            star (v x) * (U₁ x * v (hopP1 h0 x)) -
            star (v (hopP1 h0 x)) * (star (U₁ x) * v x) -
            star (v x) * (U₂ x * v (hopP2 h0 x)) -
            star (v (hopP2 h0 x)) * (star (U₂ x) * v x) := by
          intro x
          have h1 : star (U₁ x * v (hopP1 h0 x)) * (U₁ x * v (hopP1 h0 x)) =
              star (v (hopP1 h0 x)) * v (hopP1 h0 x) := by
            rw [star_mul']
            calc star (U₁ x) * star (v (hopP1 h0 x)) * (U₁ x * v (hopP1 h0 x))
                = (star (U₁ x) * U₁ x) * (star (v (hopP1 h0 x)) * v (hopP1 h0 x)) := by ring
              _ = star (v (hopP1 h0 x)) * v (hopP1 h0 x) := by rw [hU₁ x, one_mul]
          have h2 : star (U₂ x * v (hopP2 h0 x)) * (U₂ x * v (hopP2 h0 x)) =
              star (v (hopP2 h0 x)) * v (hopP2 h0 x) := by
            rw [star_mul']
            calc star (U₂ x) * star (v (hopP2 h0 x)) * (U₂ x * v (hopP2 h0 x))
                = (star (U₂ x) * U₂ x) * (star (v (hopP2 h0 x)) * v (hopP2 h0 x)) := by ring
              _ = star (v (hopP2 h0 x)) * v (hopP2 h0 x) := by rw [hU₂ x, one_mul]
          simp only [star_sub, sub_mul, mul_sub]
          rw [h1, h2]
          simp only [star_mul']
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hLHS, hRHS, hsq1, hsq2]
      ring
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.add_re]
    congr 1 <;>
    · rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- For unitary links the trace and squared Hilbert–Schmidt norm are
`4 L²` and `20 L²`, respectively, independent of the link phases. -/
theorem covLap2D_first_two_traces_field_invariant {L : ℕ} (hL : 3 ≤ L)
    (U₁ U₂ : Fin L × Fin L → ℂ) (hU₁ : ∀ x, ‖U₁ x‖ = 1) (hU₂ : ∀ x, ‖U₂ x‖ = 1) :
    let h0 : 0 < L := by omega
    Matrix.trace (covLap2D h0 U₁ U₂) = (4 * (L * L : ℕ) : ℂ) ∧
    ∑ x : Fin L × Fin L, ∑ y : Fin L × Fin L, ‖covLap2D h0 U₁ U₂ x y‖ ^ 2 =
      20 * ((L * L : ℕ) : ℝ) := by
  intro h0
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply, covLap2D, Matrix.of_apply, ↓reduceIte]
    have hdiag : ∀ x : Fin L × Fin L,
        ((4 : ℂ)
        - (if x = hopP1 h0 x then U₁ x else 0)
        - (if x = hopM1 h0 x then star (U₁ (hopM1 h0 x)) else 0)
        - (if x = hopP2 h0 x then U₂ x else 0)
        - (if x = hopM2 h0 x then star (U₂ (hopM2 h0 x)) else 0)) = (4 : ℂ) := by
      intro x
      have hd := hop_five_distinct hL x
      simp [Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2.1, Ne.symm hd.2.2.2.1]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  · have hrow : ∀ x : Fin L × Fin L,
        ∑ y : Fin L × Fin L, ‖covLap2D h0 U₁ U₂ x y‖ ^ 2 = (20 : ℝ) := by
      intro x
      have hd := hop_five_distinct hL x
      have hterm : ∀ y : Fin L × Fin L,
          ‖covLap2D h0 U₁ U₂ x y‖ ^ 2 =
          (if y = x then (16 : ℝ) else 0) +
          (if y = hopP1 h0 x then (1 : ℝ) else 0) +
          (if y = hopM1 h0 x then (1 : ℝ) else 0) +
          (if y = hopP2 h0 x then (1 : ℝ) else 0) +
          (if y = hopM2 h0 x then (1 : ℝ) else 0) := by
        intro y
        simp only [covLap2D, Matrix.of_apply]
        by_cases h0' : y = x
        · subst h0'
          simp [Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2.1, Ne.symm hd.2.2.2.1]
          norm_num
        · by_cases h1' : y = hopP1 h0 x
          · subst h1'
            simp [hd.1, hd.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hU₁]
          · by_cases h2' : y = hopM1 h0 x
            · subst h2'
              simp [hd.2.1, Ne.symm hd.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1,
                hd.2.2.2.2.2.2.2.2.2, hU₁]
            · by_cases h3' : y = hopP2 h0 x
              · subst h3'
                simp [hd.2.2.1, Ne.symm hd.2.2.2.2.2.2.1, Ne.symm hd.2.2.2.2.2.2.2.2.1,
                  hd.2.2.2.2.2.1, hU₂]
              · by_cases h4' : y = hopM2 h0 x
                · subst h4'
                  simp [hd.2.2.2.1, Ne.symm hd.2.2.2.2.2.2.2.1, Ne.symm hd.2.2.2.2.2.2.2.2.2,
                    Ne.symm hd.2.2.2.2.2.1, hU₂]
                · simp [h0', h1', h2', h3', h4']
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring

/-- For a finite spectrum satisfying the stability condition, the paired
spin contribution is nonpositive. Strict negativity requires a nonempty
spectrum and a nonzero sine. -/
theorem lattice_4d_background_spin_antiscreening {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (B : ℝ) (hstab : ∀ a, 2 * |Real.sin B| < E a) :
    (1 / 2 : ℝ) * ∑ a : ι, (Real.log (E a + 2 * Real.sin B) + Real.log (E a - 2 * Real.sin B) -
      2 * Real.log (E a)) =
      (1 / 2 : ℝ) * ∑ a : ι, Real.log (1 - (2 * Real.sin B / E a) ^ 2) ∧
    (1 / 2 : ℝ) * ∑ a : ι, Real.log (1 - (2 * Real.sin B / E a) ^ 2) ≤
      -(2 * (Real.sin B) ^ 2 * ∑ a : ι, (E a) ^ (-(2 : ℤ))) := by
  have hEpos : ∀ a, 0 < E a := fun a => lt_of_le_of_lt (by positivity) (hstab a)
  have hlt1 : ∀ a, |2 * Real.sin B / E a| < 1 := by
    intro a
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (hEpos a),
      div_lt_one (hEpos a)]
    exact hstab a
  have hterm : ∀ a : ι,
      Real.log (E a + 2 * Real.sin B) + Real.log (E a - 2 * Real.sin B) - 2 * Real.log (E a) =
      Real.log (1 + 2 * Real.sin B / E a) + Real.log (1 - 2 * Real.sin B / E a) := by
    intro a
    have hEa := hEpos a
    have h1 : E a + 2 * Real.sin B = E a * (1 + 2 * Real.sin B / E a) := by field_simp [hEa.ne']
    have h2 : E a - 2 * Real.sin B = E a * (1 - 2 * Real.sin B / E a) := by field_simp [hEa.ne']
    have hp1 : 0 < 1 + 2 * Real.sin B / E a := by linarith [(abs_lt.mp (hlt1 a)).1]
    have hp2 : 0 < 1 - 2 * Real.sin B / E a := by linarith [(abs_lt.mp (hlt1 a)).2]
    rw [h1, h2, Real.log_mul hEa.ne' hp1.ne', Real.log_mul hEa.ne' hp2.ne']
    ring
  have hpm := pm_paired_spectrum_logdet_exact_antiscreening (fun a => 2 * Real.sin B / E a) hlt1
  refine ⟨?_, ?_⟩
  · simp_rw [hterm]
    exact hpm.1
  · refine hpm.2.1.trans_eq ?_
    have hsum : ∑ a : ι, (2 * Real.sin B / E a) ^ 2 =
        4 * (Real.sin B) ^ 2 * ∑ a : ι, (E a) ^ (-(2 : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [div_pow, mul_pow, _root_.zpow_neg, zpow_ofNat, div_eq_mul_inv]
      ring
    rw [hsum]; ring

/-! ## Part 3. Shifted finite traces and conditional thermal decay -/

/-- Shifted-boundary relative discrepancy $\mathcal{D}(L, h) = 2(1 - Z_h / Z)$ for a discrete
transfer spectrum `(E_i, p_i)`. -/
def shiftedDiscrepancy {ι : Type*} [Fintype ι] (E p : ι → ℝ) (L h : ℝ) : ℝ :=
  2 * (1 - (∑ i : ι, Real.cos (h * p i) * Real.exp (-L * E i)) /
    (∑ i : ι, Real.exp (-L * E i)))

/-- The discrepancy is four times a weighted average of squared sines.
Zero momentum gives a zero contribution to the numerator. -/
theorem shifted_boundary_spectral_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    (E p : ι → ℝ) (L h : ℝ) :
    shiftedDiscrepancy E p L h =
      (4 * ∑ i : ι, (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i)) /
        (∑ i : ι, Real.exp (-L * E i)) ∧
    0 ≤ shiftedDiscrepancy E p L h ∧
    shiftedDiscrepancy E p L h ≤ 4 ∧
    (∀ i : ι, p i = 0 → (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i) = 0) := by
  have hZpos : 0 < ∑ i : ι, Real.exp (-L * E i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hcos : ∀ i : ι, (1 - Real.cos (h * p i)) * Real.exp (-L * E i) =
      2 * ((Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i)) := by
    intro i
    have h1 := Real.cos_two_mul' (h * p i / 2)
    have hcs := Real.sin_sq_add_cos_sq (h * p i / 2)
    rw [show 2 * (h * p i / 2) = h * p i by ring] at h1
    have h2 : 1 - Real.cos (h * p i) = 2 * (Real.sin (h * p i / 2)) ^ 2 := by linarith
    rw [h2]; ring
  have heq : shiftedDiscrepancy E p L h =
      (4 * ∑ i : ι, (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i)) /
        (∑ i : ι, Real.exp (-L * E i)) := by
    unfold shiftedDiscrepancy
    rw [one_sub_div hZpos.ne', ← Finset.sum_sub_distrib]
    have hsub : ∑ i : ι, (Real.exp (-L * E i) - Real.cos (h * p i) * Real.exp (-L * E i)) =
        2 * ∑ i : ι, (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hcos i; linarith
    rw [hsub]; ring
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq]
    exact div_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) hZpos.le
  · rw [heq, div_le_iff₀ hZpos]
    have hub : ∑ i : ι, (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i) ≤
        ∑ i : ι, Real.exp (-L * E i) :=
      Finset.sum_le_sum fun i _ => by
        have hs : (Real.sin (h * p i / 2)) ^ 2 ≤ 1 := by
          have := Real.sin_sq_add_cos_sq (h * p i / 2); nlinarith [sq_nonneg (Real.cos (h * p i / 2))]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hs
    linarith
  · intro i hpi; simp [hpi]

/-- For the two levels `E = p = ![0, 2π]` with `L = 1` and `h = 1/R`,
the discrepancy is bounded below by a positive multiple of `1/R²`.
This rules out uniform exponential decay for this example. -/
theorem shifted_boundary_massless_power_law_obstruction :
    let c₀ : ℝ := 16 * Real.exp (-(2 * Real.pi)) / (1 + Real.exp (-(2 * Real.pi)))
    0 < c₀ ∧
    (∀ R_p : ℝ, 2 ≤ R_p →
      c₀ / R_p ^ 2 ≤
        shiftedDiscrepancy ![0, 2 * Real.pi] ![0, 2 * Real.pi] 1 (1 / R_p)) ∧
    ¬ ∃ γ A : ℝ, 0 < γ ∧ ∀ R_p : ℝ, 2 ≤ R_p →
      Real.exp (γ * R_p) *
        shiftedDiscrepancy ![0, 2 * Real.pi] ![0, 2 * Real.pi] 1 (1 / R_p) ≤ A := by
  intro c₀
  have hexp_pos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
  have hc0_pos : 0 < c₀ := by unfold c₀; positivity
  have hlb : ∀ R_p : ℝ, 2 ≤ R_p →
      c₀ / R_p ^ 2 ≤
        shiftedDiscrepancy ![0, 2 * Real.pi] ![0, 2 * Real.pi] 1 (1 / R_p) := by
    intro R_p hR
    have hR_pos : 0 < R_p := by linarith
    have hid := (shifted_boundary_spectral_identity
      ![0, 2 * Real.pi] ![0, 2 * Real.pi] 1 (1 / R_p)).1
    rw [hid]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_div, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero, Real.exp_zero,
      zero_mul, zero_add, neg_mul, one_mul]
    have harg : 1 / R_p * (2 * Real.pi) / 2 = Real.pi / R_p := by ring
    rw [harg]
    have hle_half : Real.pi / R_p ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hR
    have hjordan : 2 / R_p ≤ Real.sin (Real.pi / R_p) := by
      have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi / R_p) hle_half
      have h2 : 2 / Real.pi * (Real.pi / R_p) = 2 / R_p := by field_simp [Real.pi_pos.ne']
      rwa [h2] at h1
    have hsq : (2 / R_p) ^ 2 ≤ (Real.sin (Real.pi / R_p)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjordan 2
    have hden_pos : 0 < 1 + Real.exp (-(2 * Real.pi)) := by positivity
    unfold c₀
    rw [div_div, div_le_div_iff₀ (by positivity) hden_pos]
    have hmul : 4 * (2 / R_p) ^ 2 * Real.exp (-(2 * Real.pi)) ≤
        4 * (Real.sin (Real.pi / R_p)) ^ 2 * Real.exp (-(2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hexp_pos.le
    have h16 : 16 * Real.exp (-(2 * Real.pi)) * (1 + Real.exp (-(2 * Real.pi))) =
        (4 * (2 / R_p) ^ 2 * Real.exp (-(2 * Real.pi))) * ((1 + Real.exp (-(2 * Real.pi))) * R_p ^ 2) := by
      field_simp [hR_pos.ne']; ring
    have h16' : 4 * (Real.sin (Real.pi / R_p)) ^ 2 * Real.exp (-(2 * Real.pi)) *
        ((1 + Real.exp (-(2 * Real.pi))) * R_p ^ 2) =
        (4 * ((Real.sin (Real.pi / R_p)) ^ 2 * Real.exp (-(2 * Real.pi)))) *
        ((1 + Real.exp (-(2 * Real.pi))) * R_p ^ 2) := by ring
    nlinarith [mul_le_mul_of_nonneg_right hmul (show 0 ≤ (1 + Real.exp (-(2 * Real.pi))) * R_p ^ 2 by positivity)]
  refine ⟨hc0_pos, hlb, ?_⟩
  rintro ⟨γ, A, hγ, hbound⟩
  -- For large R_p, exp(γ R_p) / R_p^2 ≥ (γ R_p)^3 / (6 R_p^2) = γ^3 R_p / 6 → ∞
  let R₀ : ℝ := max 2 (6 * (max A 0 + 1) / (c₀ * γ ^ 3))
  have hR0_ge2 : 2 ≤ R₀ := le_max_left _ _
  have hR0_pos : 0 < R₀ := by linarith
  have hR0_big : 6 * (max A 0 + 1) / (c₀ * γ ^ 3) ≤ R₀ := le_max_right _ _
  have hexp_cube : (γ * R₀) ^ 3 / 6 ≤ Real.exp (γ * R₀) := by
    have h3 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ γ * R₀) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
    have h0 : 0 ≤ (γ * R₀) ^ 0 / 1 := by positivity
    have h1 : 0 ≤ (γ * R₀) ^ 1 / 1 := by positivity
    have h2 : 0 ≤ (γ * R₀) ^ 2 / 2 := by positivity
    norm_num at h3 h0 h1 h2
    linarith
  have h1 := hbound R₀ hR0_ge2
  have h2 := hlb R₀ hR0_ge2
  have h3 : Real.exp (γ * R₀) * (c₀ / R₀ ^ 2) ≤ A :=
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1
  have h4 : ((γ * R₀) ^ 3 / 6) * (c₀ / R₀ ^ 2) ≤ A :=
    (mul_le_mul_of_nonneg_right hexp_cube (by positivity)).trans h3
  have h5 : ((γ * R₀) ^ 3 / 6) * (c₀ / R₀ ^ 2) = c₀ * γ ^ 3 * R₀ / 6 := by
    field_simp [hR0_pos.ne']
  rw [h5] at h4
  have h6 : max A 0 + 1 ≤ c₀ * γ ^ 3 * R₀ / 6 := by
    rw [div_le_iff₀ (by positivity : 0 < c₀ * γ ^ 3)] at hR0_big
    linarith
  linarith [le_max_left A 0]

/-- Removing a level with `E = p = 0` leaves total weight `Y`.
The discrepancy is bounded above by `4 Y / (1 + Y) ≤ 4 Y`. -/
theorem shifted_boundary_le_four_thermal_excess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (E p : ι → ℝ) (L h : ℝ) (hE0 : E i₀ = 0) (hp0 : p i₀ = 0) :
    let Y : ℝ := ∑ i ∈ Finset.univ.erase i₀, Real.exp (-L * E i)
    shiftedDiscrepancy E p L h ≤ 4 * Y / (1 + Y) ∧ 4 * Y / (1 + Y) ≤ 4 * Y := by
  intro Y
  have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  have hZ : ∑ i : ι, Real.exp (-L * E i) = 1 + Y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hE0, mul_zero, Real.exp_zero]
  have hnum_le : ∑ i : ι, (Real.sin (h * p i / 2)) ^ 2 * Real.exp (-L * E i) ≤ Y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hp0, mul_zero, zero_div, Real.sin_zero,
      zero_pow (by norm_num), zero_mul, zero_add]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs : (Real.sin (h * p i / 2)) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (h * p i / 2); nlinarith [sq_nonneg (Real.cos (h * p i / 2))]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hs
  have hid := (@shifted_boundary_spectral_identity _ _ ⟨i₀⟩ E p L h).1
  refine ⟨?_, ?_⟩
  · rw [hid, hZ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by norm_num)) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Under the initial pressure and transfer comparison hypotheses,
`4 * (exp thermal - 1)` decays exponentially. Applying this to a shifted
trace requires identifying its thermal excess with the table quantity. -/
theorem shifted_boundary_exp_decay_of_thermal_rg
    (Z : ℝ → ThermalBridge.Table) (H : ∀ x, Tori (Z x))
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
    Real.exp (γ * (R_p : ℝ)) * (4 * (Real.exp ((H (b k)).thermal n n n n) - 1)) ≤ 1 / 24 := by
  intro t_k n γ
  have hrg := thermal_seed_rg_induction Z H b ht₀ hbase hstep k
  have htk_ge : 2000 ≤ t_k := by
    have : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by norm_num)
    unfold t_k; nlinarith
  have hp_le : ThermalBridge.pressure (Z (b k)) t_k ≤ 151 / 100000 :=
    hrg.2.trans (by norm_num)
  have hrates := openai_mesh_rates_1900 (H (b k)) htk_ge hp_le
  set w := Real.exp (Real.log (96 / 1900 : ℝ) / (t_k : ℝ))
  have hn_ge : 3 * t_k ≤ n := by unfold n; exact Nat.mul_le_mul_right t_k hRp
  have htherm := (hrates.2.2.2.2 n hn_ge).2
  have hwt : w ^ t_k = 96 / 1900 := hrates.2.2.1
  have hwn : w ^ n = (96 / 1900 : ℝ) ^ R_p := by
    unfold n; rw [mul_comm R_p t_k, pow_mul, hwt]
  rw [hwn] at htherm
  have hγ_pos : 0 < γ := Real.log_pos (by norm_num)
  have hexp_inv : Real.exp (γ * (R_p : ℝ)) * (96 / 1900 : ℝ) ^ R_p = 1 := by
    rw [mul_comm γ (R_p : ℝ), Real.exp_natCast_mul, Real.exp_log (by norm_num), ← mul_pow]
    norm_num
  refine ⟨hγ_pos, ?_⟩
  have hmul : Real.exp (γ * (R_p : ℝ)) * (4 * (Real.exp ((H (b k)).thermal n n n n) - 1)) ≤
      Real.exp (γ * (R_p : ℝ)) * (4 * ((1 / 96 : ℝ) * (96 / 1900 : ℝ) ^ R_p)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htherm (by norm_num)) (Real.exp_pos _).le
  refine hmul.trans_eq ?_
  calc Real.exp (γ * (R_p : ℝ)) * (4 * ((1 / 96 : ℝ) * (96 / 1900 : ℝ) ^ R_p))
      = (1 / 24 : ℝ) * (Real.exp (γ * (R_p : ℝ)) * (96 / 1900 : ℝ) ^ R_p) := by ring
    _ = 1 / 24 := by rw [hexp_inv, mul_one]

/-! ## Part 4. Plaquette character excess and conditional SU(2) descent -/

/-- Helper: `su2Mean` has exact derivative `su2Var (x • e0) u_0` at EVERY `x : ℝ`. -/
private lemma hasDerivAt_su2Mean_all (x : ℝ) :
    HasDerivAt su2Mean (su2Var (fun k => x * e0Vec k) (fun u => u.1 0)) x := by
  have hcont0 : Continuous (fun u : SU2 => u.1 0) := continuous_su2_coord 0
  have hd := hasDerivAt_su2Expect_line (fun _ => 0) e0Vec hcont0 x
  dsimp only at hd
  have hline : (fun t => su2Expect (fun k => (0 : ℝ) + t * e0Vec k) (fun u => u.1 0)) = su2Mean := by
    funext t; unfold su2Mean; simp
  have hq : (fun u : SU2 => qdot u.1 e0Vec) = fun u => u.1 0 := by
    funext u; simpa using qdot_e0 u 1
  rw [hline] at hd
  convert hd using 1
  simp only [zero_add, su2Var, sq]
  congr 1; funext u
  rw [show qdot u.1 e0Vec = u.1 0 from congrFun hq u, hq]

/-- Helper: `r ↦ log (su2Z (r • e0))` has exact derivative `su2Mean r` at EVERY `r : ℝ`. -/
private lemma hasDerivAt_log_su2Z_e0 (r : ℝ) :
    HasDerivAt (fun t => Real.log (su2Z (fun k => t * e0Vec k))) (su2Mean r) r := by
  have hZ_deriv : HasDerivAt (fun t => su2Z (fun k => t * e0Vec k))
      (∫ u : SU2, u.1 0 * Real.exp (qdot u.1 (fun k => r * e0Vec k)) ∂su2Haar) r := by
    let F : ℝ → SU2 → ℝ := fun t u => Real.exp (t * u.1 0)
    let F' : ℝ → SU2 → ℝ := fun t u => u.1 0 * Real.exp (t * u.1 0)
    let C : ℝ := Real.exp (|r| + 1)
    have hcont0 : Continuous (fun u : SU2 => u.1 0) := continuous_su2_coord 0
    have hu0_abs : ∀ u : SU2, |u.1 0| ≤ 1 := fun u => by
      have hsq : u.1 0 ^ 2 ≤ 1 := by
        have := qnormSq_su2 u; unfold qnormSq qdot at this
        nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
      have := sq_le_sq.mp (by simpa using hsq : u.1 0 ^ 2 ≤ (1 : ℝ) ^ 2)
      rwa [abs_one] at this
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := su2Haar) (F := F) (F' := F') (bound := fun _ => C)
      (Metric.ball_mem_nhds r one_pos)
      (Eventually.of_forall fun t => (continuous_const.mul hcont0).rexp.aestronglyMeasurable)
      (su2_integrable_of_cont (continuous_const.mul hcont0).rexp)
      (hcont0.mul (continuous_const.mul hcont0).rexp).aestronglyMeasurable
      (Eventually.of_forall fun u t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_abs : |t| ≤ |r| + 1 := by have := abs_sub_abs_le_abs_sub t r; linarith
        rw [Real.norm_eq_abs]; unfold F'
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (t * u.1 0) ≤ Real.exp (|r| + 1) := by
          apply Real.exp_monotone
          have h1 : t * u.1 0 ≤ |t * u.1 0| := le_abs_self _
          rw [abs_mul] at h1
          have h2 : |t| * |u.1 0| ≤ (|r| + 1) * 1 :=
            mul_le_mul ht_abs (hu0_abs u) (abs_nonneg _) (by positivity)
          linarith
        have hmul := mul_le_mul (hu0_abs u) hexp (Real.exp_pos _).le zero_le_one
        simpa [C] using hmul)
      (integrable_const C)
      (Eventually.of_forall fun u t _ => by
        have hlin : HasDerivAt (fun s => s * u.1 0) (u.1 0) t := by
          simpa using (hasDerivAt_id t).mul_const (u.1 0)
        convert hlin.exp using 1
        unfold F'; ring)
    have hfun : (fun t => su2Z (fun k => t * e0Vec k)) = fun t => ∫ u : SU2, F t u ∂su2Haar := by
      funext t; unfold su2Z F; congr 1; funext u; rw [qdot_e0]
    rw [hfun]
    convert h.2 using 1
    apply integral_congr_ae; filter_upwards with u
    unfold F'; rw [qdot_e0]
  have hlog := hZ_deriv.log (su2Z_pos (fun k => r * e0Vec k)).ne'
  exact hlog

/-- For nonnegative coupling, the mean is between zero and `β / 4`.
The sixth powers satisfy the corresponding bound. -/
theorem su2Mean_le_quarter_mul {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ su2Mean β ∧ su2Mean β ≤ β / 4 ∧ (su2Mean β) ^ 6 ≤ (β / 4) ^ 6 := by
  have hmono : MonotoneOn (fun x => x / 4 - su2Mean x) (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.div_const 4).continuousOn).sub
        (fun x _ => (hasDerivAt_su2Mean_all x).continuousAt.continuousWithinAt)
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
        simpa using (hasDerivAt_id x).div_const (4 : ℝ)
      exact (h1.sub (hasDerivAt_su2Mean_all x)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
        simpa using (hasDerivAt_id x).div_const (4 : ℝ)
      have hd_x : HasDerivAt (fun t => t / 4 - su2Mean t)
          (1 / 4 - su2Var (fun k => x * e0Vec k) (fun u => u.1 0)) x :=
        h1.sub (hasDerivAt_su2Mean_all x)
      rw [hd_x.deriv]
      linarith [(su2_riccati_mean_lower_and_radial_var_le_quarter hx0).2]
  have hle : su2Mean β ≤ β / 4 := by
    have h0b := hmono Set.self_mem_Ici hβ hβ
    simp only [zero_div, su2Mean_zero, sub_self] at h0b
    linarith
  have hnn : 0 ≤ su2Mean β := by
    have hbar := (su2_riccati_mean_lower_and_radial_var_le_quarter hβ).1
    have hbar_nn : 0 ≤ su2RiccatiBarrier β := by unfold su2RiccatiBarrier; positivity
    linarith
  exact ⟨hnn, hle, pow_le_pow_left₀ hnn hle 6⟩

/-- Haar partition bounds and the normalized character excess. The
squared L² norm is bounded by `exp (β² / 4) - 1` for `β ≥ 0` and is
strictly below `(1/6)²` for `β ≤ 3/10`. -/
theorem su2_plaquette_partition_and_character_l2_excess_le {β : ℝ} (hβ : 0 ≤ β) :
    1 ≤ su2Z (fun k => β * e0Vec k) ∧
    su2Z (fun k => β * e0Vec k) ≤ Real.exp (β ^ 2 / 8) ∧
    (∫ u : SU2, (Real.exp (β * u.1 0) / su2Z (fun k => β * e0Vec k) - 1) ^ 2 ∂su2Haar) =
      su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 - 1 ∧
    su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 - 1 ≤
      Real.exp (β ^ 2 / 4) - 1 ∧
    (β ≤ 3 / 10 →
      su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 - 1 < (1 / 6 : ℝ) ^ 2) := by
  have hZ0 : su2Z (fun k => (0 : ℝ) * e0Vec k) = 1 := by
    unfold su2Z
    have h0 : ∀ u : SU2, qdot u.1 (fun k => (0 : ℝ) * e0Vec k) = 0 := fun u => by
      rw [qdot_e0, zero_mul]
    simp_rw [h0, Real.exp_zero, integral_const, probReal_univ, one_smul]
  -- 1. Monotonicity of log Z (increasing) and β²/8 - log Z (increasing) on [0, ∞)
  have hF_mono : MonotoneOn (fun t => Real.log (su2Z (fun k => t * e0Vec k))) (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hasDerivAt_log_su2Z_e0 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hasDerivAt_log_su2Z_e0 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hasDerivAt_log_su2Z_e0 x).deriv]
      exact (su2Mean_le_quarter_mul (interior_subset hx)).1
  have hF_ge0 : 0 ≤ Real.log (su2Z (fun k => β * e0Vec k)) := by
    have h0b := hF_mono Set.self_mem_Ici hβ hβ
    dsimp only at h0b
    rwa [hZ0, Real.log_one] at h0b
  have hZ_ge1 : 1 ≤ su2Z (fun k => β * e0Vec k) := by
    have := Real.exp_monotone hF_ge0
    rwa [Real.exp_zero, Real.exp_log (su2Z_pos _)] at this
  have hU_mono : MonotoneOn (fun t => t ^ 2 / 8 - Real.log (su2Z (fun k => t * e0Vec k))) (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.pow 2).div_const 8).continuousOn.sub
        (fun x _ => (hasDerivAt_log_su2Z_e0 x).continuousAt.continuousWithinAt)
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert hp.div_const (8 : ℝ) using 1; ring
      exact (h1.sub (hasDerivAt_log_su2Z_e0 x)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert hp.div_const (8 : ℝ) using 1; ring
      have hd : HasDerivAt (fun t => t ^ 2 / 8 - Real.log (su2Z (fun k => t * e0Vec k)))
          (x / 4 - su2Mean x) x := h1.sub (hasDerivAt_log_su2Z_e0 x)
      rw [hd.deriv]
      linarith [(su2Mean_le_quarter_mul (interior_subset hx)).2.1]
  have hZ_le_exp : su2Z (fun k => β * e0Vec k) ≤ Real.exp (β ^ 2 / 8) := by
    have h0b := hU_mono Set.self_mem_Ici hβ hβ
    dsimp only at h0b
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, hZ0, Real.log_one, sub_self] at h0b
    have hlog_le : Real.log (su2Z (fun k => β * e0Vec k)) ≤ β ^ 2 / 8 := by linarith
    have := Real.exp_monotone hlog_le
    rwa [Real.exp_log (su2Z_pos _)] at this
  -- 2. Exact L² character-excess integral identity
  have hl2_id : (∫ u : SU2, (Real.exp (β * u.1 0) / su2Z (fun k => β * e0Vec k) - 1) ^ 2 ∂su2Haar) =
      su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 - 1 := by
    set Z := su2Z (fun k => β * e0Vec k)
    have hZpos : 0 < Z := su2Z_pos _
    have hcont0 : Continuous (fun u : SU2 => u.1 0) := continuous_su2_coord 0
    have hexp_pt : (fun u : SU2 => (Real.exp (β * u.1 0) / Z - 1) ^ 2) =
        fun u => (Real.exp ((2 * β) * u.1 0) / Z ^ 2 - (2 / Z) * Real.exp (β * u.1 0)) + 1 := by
      funext u
      rw [show (2 * β) * u.1 0 = β * u.1 0 + β * u.1 0 by ring, Real.exp_add]
      field_simp [hZpos.ne']; ring
    have hi1 : Integrable (fun u : SU2 => Real.exp ((2 * β) * u.1 0) / Z ^ 2) su2Haar :=
      su2_integrable_of_cont ((continuous_const.mul hcont0).rexp.div_const _)
    have hi2 : Integrable (fun u : SU2 => (2 / Z) * Real.exp (β * u.1 0)) su2Haar :=
      su2_integrable_of_cont (continuous_const.mul (continuous_const.mul hcont0).rexp)
    have hi12 : Integrable (fun u : SU2 => Real.exp ((2 * β) * u.1 0) / Z ^ 2 -
        (2 / Z) * Real.exp (β * u.1 0)) su2Haar := hi1.sub hi2
    rw [hexp_pt, integral_add hi12 (integrable_const (1 : ℝ)), integral_sub hi1 hi2,
      integral_div, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hI1 : (∫ u : SU2, Real.exp (β * u.1 0) ∂su2Haar) = Z := by
      unfold Z su2Z; congr 1; funext u; rw [qdot_e0]
    have hI2 : (∫ u : SU2, Real.exp ((2 * β) * u.1 0) ∂su2Haar) =
        su2Z (fun k => (2 * β) * e0Vec k) := by
      unfold su2Z; congr 1; funext u; rw [qdot_e0]
    rw [hI1, hI2]
    field_simp [hZpos.ne']
    ring
  -- 3. Sharp bound log(Z(2β)/Z(β)²) ≤ β²/4 via g'(t) = 2 (su2Mean(2t) - su2Mean(t)) ≤ t/2
  have hmean_diff : ∀ t : ℝ, 0 ≤ t → su2Mean (2 * t) - su2Mean t ≤ t / 4 := by
    intro t ht
    have hmono : MonotoneOn (fun x => x / 4 - su2Mean x) (Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_id.div_const 4).continuousOn).sub
          (fun x _ => (hasDerivAt_su2Mean_all x).continuousAt.continuousWithinAt)
      · intro x _
        have h1 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) x := by
          simpa using (hasDerivAt_id x).div_const (4 : ℝ)
        exact (h1.sub (hasDerivAt_su2Mean_all x)).differentiableAt.differentiableWithinAt
      · intro x hx
        have h1 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) x := by
          simpa using (hasDerivAt_id x).div_const (4 : ℝ)
        have hd_x : HasDerivAt (fun s => s / 4 - su2Mean s)
            (1 / 4 - su2Var (fun k => x * e0Vec k) (fun u => u.1 0)) x :=
          h1.sub (hasDerivAt_su2Mean_all x)
        rw [hd_x.deriv]
        linarith [(su2_riccati_mean_lower_and_radial_var_le_quarter (interior_subset hx)).2]
    have h12 := hmono ht (by linarith : 0 ≤ 2 * t) (by linarith : t ≤ 2 * t)
    linarith
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => s ^ 2 / 4 - (Real.log (su2Z (fun k => (2 * s) * e0Vec k)) -
        2 * Real.log (su2Z (fun k => s * e0Vec k))))
        (t / 2 - (2 * su2Mean (2 * t) - 2 * su2Mean t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (t / 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hp.div_const (4 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.log (su2Z (fun k => (2 * s) * e0Vec k)))
        (2 * su2Mean (2 * t)) t := by
      have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hc : HasDerivAt (fun s : ℝ => Real.log (su2Z (fun k => (2 * s) * e0Vec k)))
          (su2Mean (2 * t) * 2) t := (hasDerivAt_log_su2Z_e0 (2 * t)).comp t hmul
      rwa [mul_comm] at hc
    have h3 : HasDerivAt (fun s : ℝ => 2 * Real.log (su2Z (fun k => s * e0Vec k)))
        (2 * su2Mean t) t := (hasDerivAt_log_su2Z_e0 t).const_mul 2
    exact h1.sub (h2.sub h3)
  have hg_mono : MonotoneOn (fun s => s ^ 2 / 4 - (Real.log (su2Z (fun k => (2 * s) * e0Vec k)) -
      2 * Real.log (su2Z (fun k => s * e0Vec k)))) (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x).deriv]
      linarith [hmean_diff x (interior_subset hx)]
  have hratio_le : su2Z (fun k => (2 * β) * e0Vec k) / (su2Z (fun k => β * e0Vec k)) ^ 2 ≤
      Real.exp (β ^ 2 / 4) := by
    have h0b := hg_mono Set.self_mem_Ici hβ hβ
    dsimp only at h0b
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, hZ0, Real.log_one, sub_self] at h0b
    have hlog_le : Real.log (su2Z (fun k => (2 * β) * e0Vec k)) -
        2 * Real.log (su2Z (fun k => β * e0Vec k)) ≤ β ^ 2 / 4 := by linarith
    have hexp_le := Real.exp_monotone hlog_le
    rw [Real.exp_sub, Real.exp_log (su2Z_pos _), show 2 * Real.log (su2Z (fun k => β * e0Vec k)) =
      Real.log ((su2Z (fun k => β * e0Vec k)) ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (pow_pos (su2Z_pos _) 2)] at hexp_le
    exact hexp_le
  refine ⟨hZ_ge1, hZ_le_exp, hl2_id, by linarith, ?_⟩
  intro hble
  have hsq_le : β ^ 2 / 4 ≤ 9 / 400 := by nlinarith
  have hexp_ub : Real.exp (β ^ 2 / 4) ≤ Real.exp (9 / 400 : ℝ) := Real.exp_monotone hsq_le
  -- Elementary bound: exp(-x) ≥ 1 - x > 0 ⇒ exp(x) ≤ (1 - x)⁻¹ = 400/391 < 1 + 1/36
  have hneg : 1 - (9 / 400 : ℝ) ≤ Real.exp (-(9 / 400 : ℝ)) := by
    have := Real.add_one_le_exp (-(9 / 400 : ℝ)); linarith
  have hexp_inv : Real.exp (9 / 400 : ℝ) ≤ (1 - (9 / 400 : ℝ))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 9 / 400)]
    have h1 := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (9 / 400 : ℝ)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  have hnum : (1 - (9 / 400 : ℝ))⁻¹ - 1 < (1 / 6 : ℝ) ^ 2 := by norm_num
  linarith

/-- A positive sequence with a fixed decrease above `1/10` reaches the
numerical row thresholds and the character bound. The two additional
lower bounds on `D_seq` and `C_seq` are carried to that scale. Requiring
the same decrease forever would contradict positivity. -/
theorem su2_paramagnetic_uv_to_dobrushin_one_seventh_bridge
    {η_para η_dia β₀ c_D c_G : ℝ}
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
        2 * Real.exp (-(Real.log 2 / γ₂) * (1 / 10 : ℝ)) := by
  intro γ₂
  obtain ⟨_, K, hK_le, hDK, hCK, _, hscale⟩ :=
    paramagnetic_blocking_breaks_one_over_beta_barrier
      (cA := 2) (η_para := η_para) (η_dia := η_dia) (βstar := 1 / 10)
      (c_D := c_D) (c_G := c_G) hnet (by norm_num) (by norm_num) hcD hcG
      hpos hstep hD_lb hC_lb (by linarith [hinit])
  rw [hinit] at hscale
  have hK_pos : 0 < β_seq K := hpos K
  have hK_abs : |β_seq K| = β_seq K := abs_of_pos hK_pos
  have hlt9 : β_seq K < 1 / 9 := lt_of_le_of_lt hK_le (by norm_num)
  have hlt7 : β_seq K < 1 / 7 := lt_of_le_of_lt hK_le (by norm_num)
  have hchar := (su2_plaquette_partition_and_character_l2_excess_le hK_pos.le).2.2.2.2
    (hK_le.trans (by norm_num))
  refine ⟨K, hK_le, hlt9, hlt7, ?_, ?_, ?_, ?_, hchar, ?_, ?_, hscale⟩
  · rw [hK_abs]; linarith
  · rw [hK_abs]; linarith
  · rw [hK_abs, neg_pos]; exact Real.log_neg (by positivity) (by linarith)
  · rw [hK_abs, neg_pos]; exact Real.log_neg (by positivity) (by linarith)
  · norm_num at hDK; linarith
  · norm_num at hCK; linarith

/-- The single-staple and Haar estimates need only the positive sequence
and its decrease above the target. For the auxiliary sequences in the
general bridge we can take the inverse powers themselves. -/
theorem su2_stopped_descent {β : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hstart : 1 / 10 < β 0)
    (hpos : ∀ k, 0 < β k) (hstep : ∀ k, 1 / 10 < β k → β (k + 1) ≤ β k - γ) :
    ∃ K : ℕ, 0 < K ∧ β K ≤ 1 / 10 ∧
      (∀ (S : Fin 4 → ℝ) (u v : SU2) (f : SU2 → ℝ), Continuous f →
        (∀ w, 0 ≤ f w ∧ f w ≤ 1) →
        18 * |su2Expect (fun i => β K * (S i + v.1 i)) f -
          su2Expect (fun i => β K * (S i + u.1 i)) f| ≤ 9 / 10) ∧
      (∫ u : SU2, (Real.exp (β K * u.1 0) / su2Z (fun i => β K * e0Vec i) - 1) ^ 2
        ∂su2Haar) < (1 / 6 : ℝ) ^ 2 := by
  obtain ⟨K, hK, _, _, _, _, _, _, hchar, _⟩ :=
    su2_paramagnetic_uv_to_dobrushin_one_seventh_bridge
      (β_seq := β) (D_seq := fun k => 1 / β k) (C_seq := fun k => 1 / β k ^ 2)
      (show 0 < γ / 2 by positivity) hstart one_pos one_pos rfl hpos
      (fun k hk => by rw [sub_zero, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
                      exact hstep k hk)
      (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨K, Nat.pos_of_ne_zero (fun he => hstart.not_ge (he ▸ hK)), hK, ?_, ?_⟩
  · intro S u v f hf h01
    have h := (su2_4d_wilson_dobrushin_one_ninth (β K) S u v hf h01).1
    rw [abs_of_pos (hpos K)] at h
    linarith
  · rw [(su2_plaquette_partition_and_character_l2_excess_le (hpos K).le).2.2.1]
    exact hchar

/-- A concrete consistency check. The sequence drops from `1/5` to `1/10`
and stays there, so demanding a decrease at equality would fail. -/
theorem su2_stopped_descent_example :
    let β : ℕ → ℝ := fun k => if k = 0 then 1 / 5 else 1 / 10
    ∃ K : ℕ, 0 < K ∧ β K = 1 / 10 ∧
      (∫ u : SU2, (Real.exp (β K * u.1 0) / su2Z (fun i => β K * e0Vec i) - 1) ^ 2
        ∂su2Haar) < (1 / 6 : ℝ) ^ 2 := by
  intro β
  obtain ⟨K, hK, _, _, hchar⟩ := su2_stopped_descent (β := β) (γ := 1 / 10)
    (by norm_num) (by norm_num [β]) (by intro k; unfold β; split <;> norm_num)
    (by intro k; cases k <;> norm_num [β])
  exact ⟨K, hK, by simp [β, hK.ne'], hchar⟩

end YMMassGap.QuantumRigidity.DobrushinParamagneticShift
