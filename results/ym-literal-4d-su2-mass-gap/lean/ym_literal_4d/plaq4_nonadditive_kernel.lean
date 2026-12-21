module

public import ym_mass_gap.quantum_rigidity.literal_4d_barta_darboux_push
public import ym_literal_4d.plaq_nonadditive_cert
public import ym_literal_4d.plaq_marginal_literal
public import ym_literal_4d.temporal_gauge_and_blocks

/-!
# Exact Literal Non-Additive 4-Link Plaquette Block Sensitivity Kernel on `SU(2)⁴`

Proves directly on literal `YMMassGap.SU2` and `YMMassGap.su2Haar` (ZERO abstract `BlockGlauberW1System`
hypotheses, ZERO `C¹` assumptions, ZERO additive-observable restriction):

1. **Exact 2-Link Product vMF Poincaré Inequality (`su2_vmf_poincare_prod2`)**:
   Using `su2_vmf_poincare_three_all_lip` and the law of total variance, for EVERY `V₁, V₂ : Fin 4 → ℝ`
   and EVERY `(L₁, L₂)`-chordal-Lipschitz `h : SU2 → SU2 → ℝ`,
     `Var_{V₁, V₂}(h) ≤ (L₁² + L₂²) / 3`.
2. **Exact 2-Link `L²` Second-Moment Bound (`su2_expect2_qdot_mul_sq_le`, `su2_expect2_qdot_sandwich_sq_le`)**:
   Applying `su2_vmf_quad_qdot_eq` twice proves that for EVERY unit quaternion `a₀ : SU2` and EVERY
   `V₁, V₂, V₃ : Fin 4 → ℝ` with `‖V₁‖, ‖V₂‖ ≤ M β`,
     `E_{V₁, V₂}[⟨V₃, a₀ * x * y⟩²] ≤ ‖V₃‖² * (1 / 4 + (3 / 4) * M2UB (M * β)²)`,
   and identically for `x * a₀ * y`.
3. **Exact Tilted 2-Link Covariance & FTC Shift Bound (`su2_tilted_expect2_shift_le`)**:
   For any log-weights `ϕ₀, ϕ₁` with oscillation `≤ osc` and `E_{V₁, V₂}[(ϕ₁ - ϕ₀)²] ≤ B²`,
     `|tiltedExpect2 V₁ V₂ ϕ₁ h - tiltedExpect2 V₁ V₂ ϕ₀ h| ≤ B * exp(osc) * √((L₁² + L₂²) / 3)`.
4. **Exact 3-Choice Non-Additive Chordal Lipschitz Bound (`plaq3_cond_chordalLip_L2`)**:
   For ANY non-additive `(v₀, v₁, v₂, v₃)`-chordal-Lipschitz observable `F : SU2⁴ → ℝ`,
   conditioning on `u₀` yields `g(u₀) = E[F(u₀, ·, ·, ·) | u₀]` with exact chordal Lipschitz constant
     `v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)`
   whenever `(3 - √2 * (1 + β / 4)) * plaqAL2 β M ≤ β / 4` (verified in pure rationals on both
   `0 ≤ β ≤ 31 / 100, M = 5` and `0 ≤ β ≤ 6 / 25, M = 5`!).
5. **Exact Literal 4-Link Plaquette Non-Additive Sensitivity Theorem (`plaq4_nonadditive_sensitivity_le`)**:
   Combines `literal_plaq_marginal_ratio_le`, `perturbed_vmf_cov_stability`, `su2_vmf_poincare_three_all_lip`,
   and `plaq3_cond_chordalLip_L2` to prove that for EVERY `V₀, V₀', V₁, V₂, V₃` with `‖V₁‖, ‖V₂‖, ‖V₃‖ ≤ M β`,
     `|plaq4Expect β V₀' V₁ V₂ V₃ F - plaq4Expect β V₀ V₁ V₂ V₃ F|`
     `≤ plaqW1Coeff β M * (v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)) * √(qnormSq (V₀' - V₀))`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush
open YMMassGap.QuantumRigidity.Literal4DBartaDarbouxPush
open YMMassGap.NonabelianRigidity
open Results.YMSU2PlaquetteDobrushin

namespace Results.YMLiteral4DSU2

/-! ## 1. Basic Continuous & Probability Helpers on `su2Expect` and `su2Expect2` -/

section Helpers

private lemma su2Z_pos_k (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq V)) ≤ Real.exp (qdot u.1 V) := fun u => by
    apply Real.exp_monotone
    have hsq : qdot u.1 V ^ 2 ≤ qnormSq V := by simpa [qnormSq_su2] using qdot_sq_le u.1 V
    exact neg_le_of_abs_le ((Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg V)).mpr (by rwa [sq_abs]))
  have hcont : Continuous (fun u : SU2 => Real.exp (qdot u.1 V)) := (continuous_qdot_su2 V).rexp
  have hle := integral_mono (integrable_const (μ := su2Haar) _)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma su2ChordDist_eq_sqrt_qnormSq (u v : SU2) :
    su2ChordDist u v = Real.sqrt (qnormSq (fun k => u.1 k - v.1 k)) := rfl

lemma continuous_of_chordalLip_k {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) : Continuous f := by
  rw [Metric.continuous_iff]
  intro u ε hε
  -- `SU2` has subspace topology from `Fin 4 → ℝ`; `su2ChordDist u v = √(∑ (u_k - v_k)^2)` is continuous at `u`!
  have hdist_cont : Continuous (fun v : SU2 => su2ChordDist v u) := by
    unfold su2ChordDist qnormSq qdot
    refine Real.continuous_sqrt.comp ?_
    have hc : ∀ k : Fin 4, Continuous (fun v : SU2 => (v.1 k - u.1 k) * (v.1 k - u.1 k)) :=
      fun k => ((continuous_su2_coord k).sub continuous_const).mul ((continuous_su2_coord k).sub continuous_const)
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have hball : {v : SU2 | su2ChordDist v u < ε / (L + 1)} ∈ nhds u := by
    have hopen : IsOpen {v : SU2 | su2ChordDist v u < ε / (L + 1)} :=
      isOpen_lt hdist_cont continuous_const
    refine hopen.mem_nhds ?_
    change su2ChordDist u u < ε / (L + 1)
    rw [su2ChordDist_self]
    positivity
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hball
  refine ⟨δ, hδ_pos, fun v hv => ?_⟩
  have hdv : su2ChordDist v u < ε / (L + 1) := hδ_sub hv
  rw [Real.dist_eq]
  calc |f v - f u| ≤ L * su2ChordDist v u := hlip v u
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdv.le hL
    _ < (L + 1) * (ε / (L + 1)) := by
      have hpos : 0 < ε / (L + 1) := by positivity
      nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma continuous_of_chordalLip2 {h : SU2 → SU2 → ℝ} {L₁ L₂ : ℝ}
    (_hL₁ : 0 ≤ L₁) (_hL₂ : 0 ≤ L₂)
    (hlip1 : ∀ u₁ u₁' u₂ : SU2, |h u₁ u₂ - h u₁' u₂| ≤ L₁ * su2ChordDist u₁ u₁')
    (hlip2 : ∀ u₁ u₂ u₂' : SU2, |h u₁ u₂ - h u₁ u₂'| ≤ L₂ * su2ChordDist u₂ u₂') :
    Continuous (fun p : SU2 × SU2 => h p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  have hd : ∀ (a : SU2), Continuous (fun b : SU2 => su2ChordDist b a) := fun a => by
    unfold su2ChordDist qnormSq qdot
    refine Real.continuous_sqrt.comp ?_
    have hc : ∀ k : Fin 4, Continuous (fun b : SU2 => (b.1 k - a.1 k) * (b.1 k - a.1 k)) :=
      fun k => ((continuous_su2_coord k).sub continuous_const).mul ((continuous_su2_coord k).sub continuous_const)
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have hcomb : Continuous (fun q : SU2 × SU2 =>
      L₁ * su2ChordDist q.1 p.1 + L₂ * su2ChordDist q.2 p.2) :=
    (continuous_const.mul ((hd p.1).comp continuous_fst)).add
      (continuous_const.mul ((hd p.2).comp continuous_snd))
  have hopen : IsOpen {q : SU2 × SU2 | L₁ * su2ChordDist q.1 p.1 + L₂ * su2ChordDist q.2 p.2 < ε} :=
    isOpen_lt hcomb continuous_const
  have hmem : {q : SU2 × SU2 | L₁ * su2ChordDist q.1 p.1 + L₂ * su2ChordDist q.2 p.2 < ε} ∈ nhds p :=
    hopen.mem_nhds (by change L₁ * su2ChordDist p.1 p.1 + L₂ * su2ChordDist p.2 p.2 < ε; simp [su2ChordDist_self, hε])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem
  refine ⟨δ, hδ_pos, fun q hq => ?_⟩
  rw [Real.dist_eq]
  calc |h q.1 q.2 - h p.1 p.2|
      = |(h q.1 q.2 - h p.1 q.2) + (h p.1 q.2 - h p.1 p.2)| := by ring_nf
    _ ≤ |h q.1 q.2 - h p.1 q.2| + |h p.1 q.2 - h p.1 p.2| := abs_add_le _ _
    _ ≤ L₁ * su2ChordDist q.1 p.1 + L₂ * su2ChordDist q.2 p.2 :=
        add_le_add (hlip1 q.1 p.1 q.2) (hlip2 p.1 q.2 p.2)
    _ < ε := hδ_sub hq

lemma continuous_su2Expect_param_k (V : Fin 4 → ℝ) {X : Type} [TopologicalSpace X]
    [FirstCountableTopology X] [CompactSpace X] [Nonempty X] {H : X → SU2 → ℝ}
    (hH : Continuous (fun p : X × SU2 => H p.1 p.2)) :
    Continuous (fun x => su2Expect V (H x)) := by
  unfold su2Expect
  refine Continuous.div_const ?_ _
  have hcont : Continuous (fun p : X × SU2 => |H p.1 p.2 * Real.exp (qdot p.2.1 V)|) :=
    (hH.mul ((continuous_qdot_su2 V).comp continuous_snd).rexp).abs
  obtain ⟨p₀, _, hp₀⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := X × SU2)) hcont.continuousOn
  refine continuous_of_dominated
    (bound := fun _ : SU2 => |H p₀.1 p₀.2 * Real.exp (qdot p₀.2.1 V)|)
    (fun x => ((hH.comp (continuous_const.prodMk continuous_id)).mul (continuous_qdot_su2 V).rexp).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact hp₀ (Set.mem_univ (x, u)))
    (integrable_const (μ := su2Haar) _)
    (Filter.Eventually.of_forall fun u =>
      (hH.comp (continuous_id.prodMk continuous_const)).mul continuous_const)

/-- Exact 1-link `su2Expect` linearity & monotonicity helpers. -/
lemma su2Expect_const_k (V : Fin 4 → ℝ) (c : ℝ) : su2Expect V (fun _ => c) = c := by
  unfold su2Expect
  rw [integral_const_mul, show (∫ a : SU2, Real.exp (qdot a.1 V) ∂su2Haar) = su2Z V from rfl,
    mul_div_cancel_right₀ c (su2Z_pos_k V).ne']

lemma su2Expect_const_mul_k (V : Fin 4 → ℝ) (c : ℝ) (f : SU2 → ℝ) :
    su2Expect V (fun u => c * f u) = c * su2Expect V f := by
  unfold su2Expect; simp_rw [mul_assoc, integral_const_mul, mul_div_assoc]

lemma su2Expect_add_k (V : Fin 4 → ℝ) {f g : SU2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    su2Expect V (fun u => f u + g u) = su2Expect V f + su2Expect V g := by
  unfold su2Expect
  have h1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 V)) su2Haar :=
    (hf.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 V)) su2Haar :=
    (hg.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : (fun u : SU2 => (f u + g u) * Real.exp (qdot u.1 V)) =
      fun u => f u * Real.exp (qdot u.1 V) + g u * Real.exp (qdot u.1 V) := by funext u; ring
  rw [hrew, integral_add h1 h2, add_div]

lemma su2Expect_sub_k (V : Fin 4 → ℝ) {f g : SU2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    su2Expect V (fun u => f u - g u) = su2Expect V f - su2Expect V g := by
  have h := su2Expect_add_k V (f := f) (g := fun u => -g u) hf hg.neg
  have hneg : su2Expect V (fun u => -g u) = -su2Expect V g := by
    have := su2Expect_const_mul_k V (-1) g; simpa using this
  have hrew : (fun u : SU2 => f u - g u) = fun u => f u + -g u := by funext u; ring
  rw [hrew, h, hneg]; ring

lemma su2Expect_mono_k (V : Fin 4 → ℝ) {f g : SU2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ u, f u ≤ g u) : su2Expect V f ≤ su2Expect V g := by
  unfold su2Expect
  apply div_le_div_of_nonneg_right _ (su2Z_pos_k V).le
  have h1 : Integrable (fun u : SU2 => f u * Real.exp (qdot u.1 V)) su2Haar :=
    (hf.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun u : SU2 => g u * Real.exp (qdot u.1 V)) su2Haar :=
    (hg.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_mono h1 h2 fun u => mul_le_mul_of_nonneg_right (hle u) (Real.exp_pos _).le

lemma su2Expect_nonneg_k (V : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : Continuous f)
    (hnn : ∀ u, 0 ≤ f u) : 0 ≤ su2Expect V f := by
  simpa [su2Expect_const_k] using su2Expect_mono_k V continuous_const hf hnn

lemma abs_su2Expect_le_k (V : Fin 4 → ℝ) {f : SU2 → ℝ} {C : ℝ} (hf : Continuous f)
    (hbd : ∀ u, |f u| ≤ C) : |su2Expect V f| ≤ C := by
  rw [abs_le]
  have h1 := su2Expect_mono_k V continuous_const hf (fun u => (abs_le.mp (hbd u)).1)
  have h2 := su2Expect_mono_k V hf continuous_const (fun u => (abs_le.mp (hbd u)).2)
  rw [su2Expect_const_k] at h1 h2
  exact ⟨h1, h2⟩

/-- Exact scaled `SU(2)` vMF Poincaré inequality: `su2Var V f ≤ L² / 3` for ALL chordal `L`-Lipschitz `f`. -/
theorem su2_vmf_poincare_three_scaled (V : Fin 4 → ℝ) {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    su2Var V f ≤ L ^ 2 / 3 := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hconst : ∀ u : SU2, f u = f 1 := fun u => by
      have h := hlip u 1; simp at h; linarith
    have hmean : su2Expect V f = f 1 := by
      have hrew : f = fun _ => f 1 := funext hconst
      rw [hrew, su2Expect_const_k]
    unfold su2Var
    have hzero : (fun u : SU2 => (f u - su2Expect V f) ^ 2) = fun _ => (0 : ℝ) := by
      funext u; rw [hconst u, hmean]; ring
    rw [hzero, su2Expect_const_k]; norm_num
  · let g : SU2 → ℝ := fun u => f u / L
    have hglip : ∀ u v : SU2, |g u - g v| ≤ su2ChordDist u v := fun u v => by
      dsimp only [g]
      rw [← sub_div, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos, mul_comm]
      exact hlip u v
    have hvar_g : su2Var V g ≤ 1 / 3 := su2_vmf_poincare_three_all_lip V hglip
    have hmean_g : su2Expect V g = su2Expect V f / L := by
      have hrew : g = fun u => L⁻¹ * f u := by funext u; dsimp only [g]; ring
      rw [hrew, su2Expect_const_mul_k]; ring
    have hvar_eq : su2Var V g = su2Var V f / L ^ 2 := by
      unfold su2Var
      have hrew : (fun u : SU2 => (g u - su2Expect V g) ^ 2) =
          fun u => (L ^ 2)⁻¹ * (f u - su2Expect V f) ^ 2 := by
        funext u; dsimp only [g]; rw [hmean_g]; field_simp [hL_pos.ne']
      rw [hrew, su2Expect_const_mul_k]; ring
    rw [hvar_eq, div_le_iff₀ (sq_pos_of_pos hL_pos)] at hvar_g
    linarith

/-- Iterated 2-link vMF expectation on `SU2 × SU2`. -/
def su2Expect2 (V₁ V₂ : Fin 4 → ℝ) (F : SU2 → SU2 → ℝ) : ℝ :=
  su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => F u₁ u₂

lemma su2Expect2_const (V₁ V₂ : Fin 4 → ℝ) (c : ℝ) :
    su2Expect2 V₁ V₂ (fun _ _ => c) = c := by
  unfold su2Expect2; simp_rw [su2Expect_const_k]

lemma su2Expect2_const_mul (V₁ V₂ : Fin 4 → ℝ) (c : ℝ) (F : SU2 → SU2 → ℝ) :
    su2Expect2 V₁ V₂ (fun u₁ u₂ => c * F u₁ u₂) = c * su2Expect2 V₁ V₂ F := by
  unfold su2Expect2; simp_rw [su2Expect_const_mul_k]

lemma su2Expect2_add (V₁ V₂ : Fin 4 → ℝ) {F G : SU2 → SU2 → ℝ}
    (hF : Continuous (fun p : SU2 × SU2 => F p.1 p.2))
    (hG : Continuous (fun p : SU2 × SU2 => G p.1 p.2)) :
    su2Expect2 V₁ V₂ (fun u₁ u₂ => F u₁ u₂ + G u₁ u₂) =
      su2Expect2 V₁ V₂ F + su2Expect2 V₁ V₂ G := by
  unfold su2Expect2
  have hstep : ∀ u₁ : SU2, su2Expect V₂ (fun u₂ => F u₁ u₂ + G u₁ u₂) =
      su2Expect V₂ (fun u₂ => F u₁ u₂) + su2Expect V₂ (fun u₂ => G u₁ u₂) := fun u₁ =>
    su2Expect_add_k V₂
      (hF.comp ((continuous_const (y := u₁)).prodMk continuous_id))
      (hG.comp ((continuous_const (y := u₁)).prodMk continuous_id))
  simp_rw [hstep]
  exact su2Expect_add_k V₁
    (continuous_su2Expect_param_k V₂ (X := SU2) hF)
    (continuous_su2Expect_param_k V₂ (X := SU2) hG)

lemma su2Expect2_mono (V₁ V₂ : Fin 4 → ℝ) {F G : SU2 → SU2 → ℝ}
    (hF : Continuous (fun p : SU2 × SU2 => F p.1 p.2))
    (hG : Continuous (fun p : SU2 × SU2 => G p.1 p.2))
    (hle : ∀ u₁ u₂, F u₁ u₂ ≤ G u₁ u₂) :
    su2Expect2 V₁ V₂ F ≤ su2Expect2 V₁ V₂ G := by
  unfold su2Expect2
  refine su2Expect_mono_k V₁
    (continuous_su2Expect_param_k V₂ (X := SU2) hF)
    (continuous_su2Expect_param_k V₂ (X := SU2) hG) fun u₁ => ?_
  exact su2Expect_mono_k V₂
    (hF.comp ((continuous_const (y := u₁)).prodMk continuous_id))
    (hG.comp ((continuous_const (y := u₁)).prodMk continuous_id))
    fun u₂ => hle u₁ u₂

lemma su2Expect2_nonneg (V₁ V₂ : Fin 4 → ℝ) {F : SU2 → SU2 → ℝ}
    (hF : Continuous (fun p : SU2 × SU2 => F p.1 p.2))
    (hnn : ∀ u₁ u₂, 0 ≤ F u₁ u₂) : 0 ≤ su2Expect2 V₁ V₂ F := by
  simpa [su2Expect2_const] using su2Expect2_mono V₁ V₂ continuous_const hF hnn

/-- **Exact 2-Link Product vMF Poincaré Inequality (`su2_vmf_poincare_prod2`)**:
For EVERY `V₁, V₂ : Fin 4 → ℝ` and EVERY `(L₁, L₂)`-chordal-Lipschitz `h : SU2 → SU2 → ℝ`:
  `su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - su2Expect2 V₁ V₂ h)²) ≤ (L₁² + L₂²) / 3`. -/
theorem su2_vmf_poincare_prod2 (V₁ V₂ : Fin 4 → ℝ) {h : SU2 → SU2 → ℝ} {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hlip1 : ∀ u₁ u₁' u₂ : SU2, |h u₁ u₂ - h u₁' u₂| ≤ L₁ * su2ChordDist u₁ u₁')
    (hlip2 : ∀ u₁ u₂ u₂' : SU2, |h u₁ u₂ - h u₁ u₂'| ≤ L₂ * su2ChordDist u₂ u₂') :
    su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - su2Expect2 V₁ V₂ h) ^ 2) ≤
      (L₁ ^ 2 + L₂ ^ 2) / 3 := by
  have hh_c : Continuous (fun p : SU2 × SU2 => h p.1 p.2) :=
    continuous_of_chordalLip2 hL₁ hL₂ hlip1 hlip2
  set c : ℝ := su2Expect2 V₁ V₂ h
  let m₂ : SU2 → ℝ := fun u₁ => su2Expect V₂ (fun u₂ => h u₁ u₂)
  have hm₂_c : Continuous m₂ := continuous_su2Expect_param_k V₂ (X := SU2) hh_c
  -- Exact law of total variance in `u₂`:
  have hcond : ∀ u₁ : SU2,
      su2Expect V₂ (fun u₂ => (h u₁ u₂ - c) ^ 2) =
        su2Var V₂ (fun u₂ => h u₁ u₂) + (m₂ u₁ - c) ^ 2 := by
    intro u₁
    have hhu₁ : Continuous (fun u₂ : SU2 => h u₁ u₂) :=
      hh_c.comp ((continuous_const (y := u₁)).prodMk continuous_id)
    have hexp : (fun u₂ : SU2 => (h u₁ u₂ - c) ^ 2) =
        fun u₂ => (h u₁ u₂ - m₂ u₁) ^ 2 +
          ((2 * (m₂ u₁ - c)) * (h u₁ u₂ - m₂ u₁) + (m₂ u₁ - c) ^ 2) := by
      funext u₂; ring
    rw [hexp]
    rw [su2Expect_add_k V₂ (f := fun u₂ => (h u₁ u₂ - m₂ u₁) ^ 2)
      (g := fun u₂ => 2 * (m₂ u₁ - c) * (h u₁ u₂ - m₂ u₁) + (m₂ u₁ - c) ^ 2)
      ((hhu₁.sub continuous_const).pow 2)
      ((continuous_const.mul (hhu₁.sub continuous_const)).add continuous_const)]
    rw [su2Expect_add_k V₂ (f := fun u₂ => 2 * (m₂ u₁ - c) * (h u₁ u₂ - m₂ u₁))
      (g := fun _ => (m₂ u₁ - c) ^ 2)
      (continuous_const.mul (hhu₁.sub continuous_const)) continuous_const]
    rw [su2Expect_const_mul_k, su2Expect_sub_k V₂ (f := fun u₂ => h u₁ u₂) (g := fun _ => m₂ u₁) hhu₁ continuous_const,
      su2Expect_const_k, su2Expect_const_k]
    change su2Var V₂ (fun u₂ => h u₁ u₂) + (2 * (m₂ u₁ - c) * (m₂ u₁ - m₂ u₁) + (m₂ u₁ - c) ^ 2) = _
    ring
  have hvar2_le : ∀ u₁ : SU2, su2Var V₂ (fun u₂ => h u₁ u₂) ≤ L₂ ^ 2 / 3 := fun u₁ =>
    su2_vmf_poincare_three_scaled V₂ hL₂ (hlip2 u₁)
  have hm₂_lip : ∀ u₁ u₁' : SU2, |m₂ u₁ - m₂ u₁'| ≤ L₁ * su2ChordDist u₁ u₁' := fun u₁ u₁' => by
    dsimp only [m₂]
    have hc1 : Continuous (fun u₂ : SU2 => h u₁ u₂) := hh_c.comp ((continuous_const (y := u₁)).prodMk continuous_id)
    have hc2 : Continuous (fun u₂ : SU2 => h u₁' u₂) := hh_c.comp ((continuous_const (y := u₁')).prodMk continuous_id)
    rw [← su2Expect_sub_k V₂ hc1 hc2]
    exact abs_su2Expect_le_k V₂ (hc1.sub hc2) (fun u₂ => hlip1 u₁ u₁' u₂)
  have hvar1_le : su2Var V₁ m₂ ≤ L₁ ^ 2 / 3 := su2_vmf_poincare_three_scaled V₁ hL₁ hm₂_lip
  have htot_le : su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - c) ^ 2) ≤
      su2Expect V₁ (fun u₁ => L₂ ^ 2 / 3 + (m₂ u₁ - c) ^ 2) := by
    unfold su2Expect2
    simp_rw [hcond]
    have hvar2_c : Continuous (fun u₁ : SU2 => su2Expect V₂ (fun u₂ => (h u₁ u₂ - c) ^ 2)) :=
      continuous_su2Expect_param_k V₂ (X := SU2) ((hh_c.sub continuous_const).pow 2)
    refine su2Expect_mono_k V₁ ?_ (continuous_const.add ((hm₂_c.sub continuous_const).pow 2)) fun u₁ => ?_
    · simpa only [← hcond] using hvar2_c
    · linarith [hvar2_le u₁]
  rw [su2Expect_add_k V₁ (f := fun _ => L₂ ^ 2 / 3) (g := fun u₁ => (m₂ u₁ - c) ^ 2)
    continuous_const ((hm₂_c.sub continuous_const).pow 2), su2Expect_const_k] at htot_le
  have hm₂_mean : su2Expect V₁ m₂ = c := rfl
  change su2Expect V₁ (fun u₁ => (m₂ u₁ - su2Expect V₁ m₂) ^ 2) ≤ L₁ ^ 2 / 3 at hvar1_le
  rw [hm₂_mean] at hvar1_le
  linarith

end Helpers

/-! ## 2. Exact 2-Link `L²` Second-Moment Bound on `S³ × S³` -/

section SecondMoment2

/-- Exact 2-link `L²` second-moment bound for `a₀ * x * y` on `SU2 × SU2`. -/
theorem su2_expect2_qdot_mul_sq_le {M β : ℝ} (_hM : 0 ≤ M) (_hβ : 0 ≤ β)
    {V₁ V₂ V₃ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β)
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (a₀ : SU2) :
    su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2) ≤
      qnormSq V₃ * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) := by
  set r₁ := Real.sqrt (qnormSq V₁) with hr₁_def
  set r₂ := Real.sqrt (qnormSq V₂) with hr₂_def
  let vHat : (Fin 4 → ℝ) → Fin 4 → ℝ := fun V =>
    let r := Real.sqrt (qnormSq V)
    fun k => if r = 0 then 0 else V k / r
  have hvHat_norm : ∀ V : Fin 4 → ℝ, qnormSq (vHat V) = if Real.sqrt (qnormSq V) = 0 then 0 else 1 := fun V => by
    unfold vHat; dsimp only; set r := Real.sqrt (qnormSq V)
    split_ifs with hr
    · unfold qnormSq qdot; ring
    · have hr2 : r ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
      unfold qnormSq qdot at hr2 ⊢; field_simp [hr]; linear_combination hr2.symm
  -- Rewrite `qdot V₃ (a₀ * x * y).1 = qdot y.1 (SU2.qmul (SU2.qconj (a₀ * x).1) V₃)`:
  have hy_adj : ∀ x y : SU2, qdot V₃ (a₀ * x * y).1 =
      qdot y.1 (SU2.qmul (SU2.qconj (a₀ * x).1) V₃) := fun x y => by
    have hcomm : qdot V₃ (a₀ * x * y).1 = qdot (a₀ * x * y).1 V₃ := by unfold qdot; ring
    rw [hcomm, qdot_qmul_left_adj]
  have hqn_y : ∀ x : SU2, qnormSq (SU2.qmul (SU2.qconj (a₀ * x).1) V₃) = qnormSq V₃ := fun x => by
    rw [qnormSq_qmul, qnormSq_qconj, qnormSq_su2 (a₀ * x), one_mul]
  -- Evaluate `y`-expectation of `qdot² - (1/4) qnormSq V₃`:
  have hy_step : ∀ x : SU2,
      su2Expect V₂ (fun y => (qdot V₃ (a₀ * x * y).1) ^ 2 - (1 / 4) * qnormSq V₃) =
        su2Aniso2 r₂ * ((if r₂ = 0 then 0 else (qdot x.1 (SU2.qmul (SU2.qconj a₀.1) (SU2.qmul V₃ (SU2.qconj (vHat V₂))))) ^ 2) -
          (1 / 4) * qnormSq V₃) := by
    intro x
    have hrew : (fun y : SU2 => (qdot V₃ (a₀ * x * y).1) ^ 2 - (1 / 4) * qnormSq V₃) =
        fun y => (qdot y.1 (SU2.qmul (SU2.qconj (a₀ * x).1) V₃)) ^ 2 -
          (1 / 4) * qnormSq (SU2.qmul (SU2.qconj (a₀ * x).1) V₃) := by
      funext y; rw [hy_adj x y, hqn_y x]
    rw [hrew, su2_vmf_quad_qdot_eq, hqn_y x]
    congr 1; congr 1
    by_cases hr2 : r₂ = 0
    · simp [← hr₂_def, hr2]
    · simp only [← hr₂_def, hr2, ↓reduceIte]
      congr 1
      have h1 : qdot V₂ (SU2.qmul (SU2.qconj (a₀ * x).1) V₃) / r₂ =
          qdot (vHat V₂) (SU2.qmul (SU2.qconj (a₀ * x).1) V₃) := by
        unfold vHat qdot; simp only [← hr₂_def, hr2, ↓reduceIte]; field_simp [hr2]
      rw [h1]
      change qdot (vHat V₂) (SU2.qmul (SU2.qconj (SU2.qmul a₀.1 x.1)) V₃) =
        qdot x.1 (SU2.qmul (SU2.qconj a₀.1) (SU2.qmul V₃ (SU2.qconj (vHat V₂))))
      unfold qdot SU2.qmul SU2.qconj; ring
  -- Evaluate `x`-expectation:
  have hsub : su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2) - (1 / 4) * qnormSq V₃ =
      su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2 - (1 / 4) * qnormSq V₃) := by
    have hq_c : Continuous (fun p : SU2 × SU2 => (qdot V₃ (a₀ * p.1 * p.2).1) ^ 2) := by
      have hm : Continuous (fun p : SU2 × SU2 => a₀ * p.1 * p.2) :=
        (continuous_const.mul continuous_fst).mul continuous_snd
      have hcomm : (fun p : SU2 × SU2 => (qdot V₃ (a₀ * p.1 * p.2).1) ^ 2) =
          fun p => (qdot (a₀ * p.1 * p.2).1 V₃) ^ 2 := by funext p; unfold qdot; ring
      rw [hcomm]; exact ((continuous_qdot_su2 V₃).comp hm).pow 2
    have hadd := su2Expect2_add V₁ V₂
      (F := fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2 - (1 / 4) * qnormSq V₃)
      (G := fun _ _ => (1 / 4) * qnormSq V₃)
      (hq_c.sub continuous_const) continuous_const
    have hrew : (fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2 - (1 / 4) * qnormSq V₃ + (1 / 4) * qnormSq V₃) =
        fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2 := by funext x y; ring
    rw [hrew, su2Expect2_const] at hadd; linarith
  have hdiff_le : |su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2 - (1 / 4) * qnormSq V₃)| ≤
      (3 / 4) * qnormSq V₃ * (M2UB (M * β)) ^ 2 := by
    unfold su2Expect2
    simp_rw [hy_step, su2Expect_const_mul_k]
    by_cases hr2 : r₂ = 0
    · simp only [hr2, su2Aniso2_zero, zero_mul, abs_zero]
      have hqnn := qnormSq_nonneg V₃; have hm2 := M2UB_nonneg (h := M * β); positivity
    · simp only [hr2, ↓reduceIte]
      set W : Fin 4 → ℝ := SU2.qmul (SU2.qconj a₀.1) (SU2.qmul V₃ (SU2.qconj (vHat V₂)))
      have hqnW : qnormSq W = qnormSq V₃ := by
        unfold W
        rw [qnormSq_qmul, qnormSq_qconj, qnormSq_su2 a₀, one_mul, qnormSq_qmul, qnormSq_qconj,
          hvHat_norm, ← hr₂_def]; simp [hr2]
      have hrew : (fun x : SU2 => qdot x.1 W ^ 2 - (1 / 4) * qnormSq V₃) =
          fun x => qdot x.1 W ^ 2 - (1 / 4) * qnormSq W := by funext x; rw [hqnW]
      rw [hrew, su2_vmf_quad_qdot_eq, hqnW]
      by_cases hr1 : r₁ = 0
      · simp only [← hr₁_def, hr1, su2Aniso2_zero, zero_mul, mul_zero, abs_zero]
        have hqnn := qnormSq_nonneg V₃; have hm2 := M2UB_nonneg (h := M * β); positivity
      · simp only [← hr₁_def, hr1, ↓reduceIte]
        have hq_bd : |(qdot V₁ W / r₁) ^ 2 - (1 / 4) * qnormSq V₃| ≤ (3 / 4) * qnormSq V₃ := by
          have hcs := qdot_sq_le V₁ W
          rw [hqnW] at hcs
          have hr1_sq : r₁ ^ 2 = qnormSq V₁ := Real.sq_sqrt (qnormSq_nonneg V₁)
          have hr1_pos : 0 < r₁ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr1)
          have hsq : (qdot V₁ W / r₁) ^ 2 ≤ qnormSq V₃ := by
            rw [div_pow, hr1_sq, div_le_iff₀ (by rw [← hr1_sq]; positivity)]
            linarith
          have hnn : 0 ≤ (qdot V₁ W / r₁) ^ 2 := sq_nonneg _
          rw [abs_le]; constructor <;> linarith [qnormSq_nonneg V₃]
        have ha1_le : su2Aniso2 r₁ ≤ M2UB (M * β) :=
          (su2Aniso2_le_M2UB (Real.sqrt_nonneg _)).trans (M2UB_mono (Real.sqrt_nonneg _) hV₁)
        have ha2_le : su2Aniso2 r₂ ≤ M2UB (M * β) :=
          (su2Aniso2_le_M2UB (Real.sqrt_nonneg _)).trans (M2UB_mono (Real.sqrt_nonneg _) hV₂)
        have ha1_nn : 0 ≤ su2Aniso2 r₁ := su2Aniso2_nonneg_all (Real.sqrt_nonneg _)
        have ha2_nn : 0 ≤ su2Aniso2 r₂ := su2Aniso2_nonneg_all (Real.sqrt_nonneg _)
        rw [abs_mul, abs_mul, abs_of_nonneg ha2_nn, abs_of_nonneg ha1_nn]
        have hprod : su2Aniso2 r₂ * su2Aniso2 r₁ ≤ (M2UB (M * β)) ^ 2 := by
          rw [sq]; exact mul_le_mul ha2_le ha1_le ha1_nn M2UB_nonneg
        calc su2Aniso2 r₂ * (su2Aniso2 r₁ * |(qdot V₁ W / r₁) ^ 2 - (1 / 4) * qnormSq V₃|)
            = (su2Aniso2 r₂ * su2Aniso2 r₁) * |(qdot V₁ W / r₁) ^ 2 - (1 / 4) * qnormSq V₃| := by ring
          _ ≤ (M2UB (M * β)) ^ 2 * ((3 / 4) * qnormSq V₃) :=
              mul_le_mul hprod hq_bd (abs_nonneg _) (sq_nonneg _)
          _ = (3 / 4) * qnormSq V₃ * (M2UB (M * β)) ^ 2 := by ring
  linarith [(abs_le.mp hdiff_le).2]

/-- Exact 2-link `L²` second-moment bound for the sandwich product `x * a₀ * y` on `SU2 × SU2`. -/
theorem su2_expect2_qdot_sandwich_sq_le {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    {V₁ V₂ V₃ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β)
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (a₀ : SU2) :
    su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (x * a₀ * y).1) ^ 2) ≤
      qnormSq V₃ * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) := by
  -- Change variable `x' = x * a₀`? Even simpler: `x ↦ x * a₀` preserves `su2Haar` and shifts `V₁ ↦ V₁ * a₀` with same norm!
  let V₁' : Fin 4 → ℝ := SU2.qmul V₁ a₀.1
  have hqn1 : qnormSq V₁' = qnormSq V₁ := by
    unfold V₁'; rw [qnormSq_qmul, qnormSq_su2 a₀, mul_one]
  have hV₁' : Real.sqrt (qnormSq V₁') ≤ M * β := by rw [hqn1]; exact hV₁
  have hshift : su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (x * a₀ * y).1) ^ 2) =
      su2Expect2 V₁' V₂ (fun x y => (qdot V₃ (1 * x * y).1) ^ 2) := by
    unfold su2Expect2
    have hZeq : su2Z V₁' = su2Z V₁ := by
      rw [su2Z_eq_norm_e0 V₁', su2Z_eq_norm_e0 V₁, hqn1]
    show (∫ x : SU2, (su2Expect V₂ fun y => (qdot V₃ (x * a₀ * y).1) ^ 2) * Real.exp (qdot x.1 V₁) ∂su2Haar) / su2Z V₁ =
      (∫ x : SU2, (su2Expect V₂ fun y => (qdot V₃ (1 * x * y).1) ^ 2) * Real.exp (qdot x.1 V₁') ∂su2Haar) / su2Z V₁'
    rw [hZeq]; congr 1
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := su2Haar)
      (fun x : SU2 => (su2Expect V₂ fun y => qdot V₃ (1 * x * y).1 ^ 2) * Real.exp (qdot x.1 V₁')) a₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hq : qdot (x * a₀).1 V₁' = qdot x.1 V₁ := by
      change qdot (SU2.qmul x.1 a₀.1) (SU2.qmul V₁ a₀.1) = qdot x.1 V₁
      have ha := a₀.2
      unfold qdot SU2.qmul
      linear_combination (x.1 0 * V₁ 0 + x.1 1 * V₁ 1 + x.1 2 * V₁ 2 + x.1 3 * V₁ 3) * ha
    simp only [one_mul, hq]
  rw [hshift]
  exact su2_expect2_qdot_mul_sq_le hM hβ hV₁' hV₂ 1

end SecondMoment2

/-! ## 3. Exact Tilted 2-Link Covariance & FTC Interpolation Bound -/

section Tilted2

/-- Tilted 2-link vMF expectation `E_{V₁, V₂}[h * exp ϕ] / E_{V₁, V₂}[exp ϕ]`. -/
def tiltedExpect2 (V₁ V₂ : Fin 4 → ℝ) (ϕ h : SU2 → SU2 → ℝ) : ℝ :=
  su2Expect2 V₁ V₂ (fun u₁ u₂ => h u₁ u₂ * Real.exp (ϕ u₁ u₂)) /
    su2Expect2 V₁ V₂ (fun u₁ u₂ => Real.exp (ϕ u₁ u₂))

private lemma su2Expect2_exp_pos (V₁ V₂ : Fin 4 → ℝ) {ϕ : SU2 → SU2 → ℝ}
    (hϕ : Continuous (fun p : SU2 × SU2 => ϕ p.1 p.2)) :
    0 < su2Expect2 V₁ V₂ (fun u₁ u₂ => Real.exp (ϕ u₁ u₂)) := by
  obtain ⟨p₀, _, hp₀⟩ :=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SU2 × SU2)) hϕ.continuousOn
  have hle : su2Expect2 V₁ V₂ (fun _ _ => Real.exp (ϕ p₀.1 p₀.2)) ≤
      su2Expect2 V₁ V₂ (fun u₁ u₂ => Real.exp (ϕ u₁ u₂)) :=
    su2Expect2_mono V₁ V₂ continuous_const hϕ.rexp fun u₁ u₂ =>
      Real.exp_le_exp.mpr (hp₀ (Set.mem_univ (u₁, u₂)))
  rw [su2Expect2_const] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Exact Tilted 2-Link Covariance & FTC Shift Bound (`su2_tilted_expect2_shift_le`)**:
For any `(L₁, L₂)`-chordal-Lipschitz `h`, and continuous `ϕ₀, ϕ₁` with oscillation `≤ osc`
and `su2Expect2 V₁ V₂ (fun x y => (ϕ₁ x y - ϕ₀ x y)²) ≤ B²` (`0 ≤ B, osc`):
  `|tiltedExpect2 V₁ V₂ ϕ₁ h - tiltedExpect2 V₁ V₂ ϕ₀ h| ≤ B * exp(osc) * √((L₁² + L₂²) / 3)`. -/
theorem su2_tilted_expect2_shift_le (V₁ V₂ : Fin 4 → ℝ)
    {h ϕ₀ ϕ₁ : SU2 → SU2 → ℝ} {L₁ L₂ osc B : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (_hosc : 0 ≤ osc) (hB : 0 ≤ B)
    (hlip1 : ∀ u₁ u₁' u₂ : SU2, |h u₁ u₂ - h u₁' u₂| ≤ L₁ * su2ChordDist u₁ u₁')
    (hlip2 : ∀ u₁ u₂ u₂' : SU2, |h u₁ u₂ - h u₁ u₂'| ≤ L₂ * su2ChordDist u₂ u₂')
    (hϕ₀_c : Continuous (fun p : SU2 × SU2 => ϕ₀ p.1 p.2))
    (hϕ₁_c : Continuous (fun p : SU2 × SU2 => ϕ₁ p.1 p.2))
    (hϕ₀_osc : ∀ u₁ u₂ u₁' u₂' : SU2, ϕ₀ u₁ u₂ - ϕ₀ u₁' u₂' ≤ osc)
    (hϕ₁_osc : ∀ u₁ u₂ u₁' u₂' : SU2, ϕ₁ u₁ u₂ - ϕ₁ u₁' u₂' ≤ osc)
    (hΔ_l2 : su2Expect2 V₁ V₂ (fun u₁ u₂ => (ϕ₁ u₁ u₂ - ϕ₀ u₁ u₂) ^ 2) ≤ B ^ 2) :
    |tiltedExpect2 V₁ V₂ ϕ₁ h - tiltedExpect2 V₁ V₂ ϕ₀ h| ≤
      B * Real.exp osc * Real.sqrt ((L₁ ^ 2 + L₂ ^ 2) / 3) := by
  have hh_c : Continuous (fun p : SU2 × SU2 => h p.1 p.2) :=
    continuous_of_chordalLip2 hL₁ hL₂ hlip1 hlip2
  let Δ : SU2 → SU2 → ℝ := fun u₁ u₂ => ϕ₁ u₁ u₂ - ϕ₀ u₁ u₂
  have hΔ_c : Continuous (fun p : SU2 × SU2 => Δ p.1 p.2) := hϕ₁_c.sub hϕ₀_c
  let ϕs : ℝ → SU2 → SU2 → ℝ := fun s u₁ u₂ => ϕ₀ u₁ u₂ + s * Δ u₁ u₂
  let N : ℝ → ℝ := fun s => su2Expect2 V₁ V₂ (fun u₁ u₂ => h u₁ u₂ * Real.exp (ϕs s u₁ u₂))
  let D : ℝ → ℝ := fun s => su2Expect2 V₁ V₂ (fun u₁ u₂ => Real.exp (ϕs s u₁ u₂))
  let N' : ℝ → ℝ := fun s => su2Expect2 V₁ V₂ (fun u₁ u₂ => h u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂))
  let D' : ℝ → ℝ := fun s => su2Expect2 V₁ V₂ (fun u₁ u₂ => Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂))
  have hϕs_c : ∀ s : ℝ, Continuous (fun p : SU2 × SU2 => ϕs s p.1 p.2) := fun s =>
    hϕ₀_c.add (continuous_const.mul hΔ_c)
  have hD_pos : ∀ s : ℝ, 0 < D s := fun s => su2Expect2_exp_pos V₁ V₂ (hϕs_c s)
  -- Differentiate `s ↦ su2Expect2 V₁ V₂ (fun u₁ u₂ => G u₁ u₂ * exp (ϕ₀ u₁ u₂ + s * Δ u₁ u₂))`:
  have hderiv_param : ∀ (G : SU2 → SU2 → ℝ), Continuous (fun p : SU2 × SU2 => G p.1 p.2) →
      ∀ s : ℝ, HasDerivAt
        (fun t => su2Expect2 V₁ V₂ (fun u₁ u₂ => G u₁ u₂ * Real.exp (ϕs t u₁ u₂)))
        (su2Expect2 V₁ V₂ (fun u₁ u₂ => G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂))) s := by
    intro G hG s
    -- Inner derivative for each fixed `u₁` and ANY `t₀ : ℝ`:
    have hinner : ∀ (t₀ : ℝ) (u₁ : SU2), HasDerivAt
        (fun t => su2Expect V₂ (fun u₂ => G u₁ u₂ * Real.exp (ϕs t u₁ u₂)))
        (su2Expect V₂ (fun u₂ => G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t₀ u₁ u₂))) t₀ := by
      intro t₀ u₁
      unfold su2Expect
      refine HasDerivAt.div_const ?_ _
      have hbd_c : Continuous (fun u₂ : SU2 =>
          |G u₁ u₂ * Δ u₁ u₂| * Real.exp (ϕ₀ u₁ u₂ + (|t₀| + 1) * |Δ u₁ u₂| + qdot u₂.1 V₂)) := by
        have hG1 := hG.comp ((continuous_const (y := u₁)).prodMk continuous_id)
        have hΔ1 := hΔ_c.comp ((continuous_const (y := u₁)).prodMk continuous_id)
        have hϕ01 := hϕ₀_c.comp ((continuous_const (y := u₁)).prodMk continuous_id)
        exact ((hG1.mul hΔ1).abs).mul ((hϕ01.add (continuous_const.mul hΔ1.abs)).add (continuous_qdot_su2 V₂)).rexp
      obtain ⟨u₂0, _, hu₂0⟩ :=
        isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SU2)) hbd_c.continuousOn
      let K : ℝ := |G u₁ u₂0 * Δ u₁ u₂0| *
        Real.exp (ϕ₀ u₁ u₂0 + (|t₀| + 1) * |Δ u₁ u₂0| + qdot u₂0.1 V₂)
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := su2Haar) (Metric.ball_mem_nhds t₀ zero_lt_one)
        (F := fun t u₂ => G u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂))
        (F' := fun t u₂ => G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂))
        (bound := fun _ => K)
        (Filter.Eventually.of_forall fun t =>
          (((hG.comp ((continuous_const (y := u₁)).prodMk continuous_id)).mul
            ((hϕs_c t).comp ((continuous_const (y := u₁)).prodMk continuous_id)).rexp).mul
            (continuous_qdot_su2 V₂).rexp).aestronglyMeasurable)
        ((((hG.comp ((continuous_const (y := u₁)).prodMk continuous_id)).mul
            ((hϕs_c t₀).comp ((continuous_const (y := u₁)).prodMk continuous_id)).rexp).mul
            (continuous_qdot_su2 V₂).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((((hG.comp ((continuous_const (y := u₁)).prodMk continuous_id)).mul
            (hΔ_c.comp ((continuous_const (y := u₁)).prodMk continuous_id))).mul
            ((hϕs_c t₀).comp ((continuous_const (y := u₁)).prodMk continuous_id)).rexp).mul
            (continuous_qdot_su2 V₂).rexp).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u₂ t ht => by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have ht_le : t * Δ u₁ u₂ ≤ (|t₀| + 1) * |Δ u₁ u₂| := by
            have hta : |t| ≤ |t₀| + 1 := by
              have h1 : |t - t₀| < 1 := ht
              linarith [abs_sub_abs_le_abs_sub t t₀]
            calc t * Δ u₁ u₂ ≤ |t * Δ u₁ u₂| := le_abs_self _
              _ = |t| * |Δ u₁ u₂| := abs_mul t _
              _ ≤ (|t₀| + 1) * |Δ u₁ u₂| := mul_le_mul_of_nonneg_right hta (abs_nonneg _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            mul_assoc, ← Real.exp_add]
          have hle1 : |G u₁ u₂ * Δ u₁ u₂| * Real.exp (ϕs t u₁ u₂ + qdot u₂.1 V₂) ≤
              |G u₁ u₂ * Δ u₁ u₂| * Real.exp (ϕ₀ u₁ u₂ + (|t₀| + 1) * |Δ u₁ u₂| + qdot u₂.1 V₂) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [ϕs]; linarith)) (abs_nonneg _)
          exact hle1.trans (hu₂0 (Set.mem_univ u₂)))
        (integrable_const (μ := su2Haar) K)
        (Filter.Eventually.of_forall fun u₂ t _ => by
          have hd1 : HasDerivAt (fun τ => ϕ₀ u₁ u₂ + τ * Δ u₁ u₂) (Δ u₁ u₂) t := by
            simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (Δ u₁ u₂)).const_add (ϕ₀ u₁ u₂)
          have hd2 := (hd1.exp.const_mul (G u₁ u₂)).mul_const (Real.exp (qdot u₂.1 V₂))
          convert hd2 using 1; ring)
      exact h.2
    -- Outer derivative in `u₁`:
    unfold su2Expect2 su2Expect
    refine HasDerivAt.div_const ?_ _
    have hbd_c : Continuous (fun p : SU2 × SU2 =>
        |G p.1 p.2 * Δ p.1 p.2| * Real.exp (ϕ₀ p.1 p.2 + (|s| + 1) * |Δ p.1 p.2| + qdot p.2.1 V₂ + qdot p.1.1 V₁)) :=
      ((hG.mul hΔ_c).abs).mul
        (((hϕ₀_c.add (continuous_const.mul hΔ_c.abs)).add
          ((continuous_qdot_su2 V₂).comp continuous_snd)).add
          ((continuous_qdot_su2 V₁).comp continuous_fst)).rexp
    obtain ⟨p₀, _, hp₀⟩ :=
      isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SU2 × SU2)) hbd_c.continuousOn
    let K : ℝ := |G p₀.1 p₀.2 * Δ p₀.1 p₀.2| *
      Real.exp (ϕ₀ p₀.1 p₀.2 + (|s| + 1) * |Δ p₀.1 p₀.2| + qdot p₀.2.1 V₂ + qdot p₀.1.1 V₁) / su2Z V₂
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := su2Haar) (Metric.ball_mem_nhds s zero_lt_one)
      (F := fun t u₁ => su2Expect V₂ (fun u₂ => G u₁ u₂ * Real.exp (ϕs t u₁ u₂)) * Real.exp (qdot u₁.1 V₁))
      (F' := fun t u₁ => su2Expect V₂ (fun u₂ => G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂)) * Real.exp (qdot u₁.1 V₁))
      (bound := fun _ => K)
      (Filter.Eventually.of_forall fun t =>
        ((continuous_su2Expect_param_k V₂ (X := SU2) (hG.mul (hϕs_c t).rexp)).mul (continuous_qdot_su2 V₁).rexp).aestronglyMeasurable)
      (((continuous_su2Expect_param_k V₂ (X := SU2) (hG.mul (hϕs_c s).rexp)).mul (continuous_qdot_su2 V₁).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_su2Expect_param_k V₂ (X := SU2) ((hG.mul hΔ_c).mul (hϕs_c s).rexp)).mul (continuous_qdot_su2 V₁).rexp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u₁ t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have hta : |t| ≤ |s| + 1 := by linarith [abs_sub_abs_le_abs_sub t s, ht]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        unfold su2Expect
        rw [abs_div, abs_of_pos (su2Z_pos_k V₂), div_mul_eq_mul_div, div_le_div_iff_of_pos_right (su2Z_pos_k V₂)]
        have hnum_le : |∫ u₂ : SU2, G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂) ∂su2Haar| *
            Real.exp (qdot u₁.1 V₁) ≤
            |G p₀.1 p₀.2 * Δ p₀.1 p₀.2| *
              Real.exp (ϕ₀ p₀.1 p₀.2 + (|s| + 1) * |Δ p₀.1 p₀.2| + qdot p₀.2.1 V₂ + qdot p₀.1.1 V₁) := by
          have hint1 : Integrable (fun u₂ : SU2 => |G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂)|) su2Haar :=
            ((((hG.comp ((continuous_const (y := u₁)).prodMk continuous_id)).mul
              (hΔ_c.comp ((continuous_const (y := u₁)).prodMk continuous_id))).mul
              ((hϕs_c t).comp ((continuous_const (y := u₁)).prodMk continuous_id)).rexp).mul
              (continuous_qdot_su2 V₂).rexp).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have h1 : |∫ u₂ : SU2, G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂) ∂su2Haar| ≤
              ∫ u₂ : SU2, |G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂)| ∂su2Haar := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := su2Haar)
              (fun u₂ : SU2 => G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂))
          have h2 : (∫ u₂ : SU2, |G u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs t u₁ u₂) * Real.exp (qdot u₂.1 V₂)| ∂su2Haar) *
              Real.exp (qdot u₁.1 V₁) ≤
              |G p₀.1 p₀.2 * Δ p₀.1 p₀.2| *
                Real.exp (ϕ₀ p₀.1 p₀.2 + (|s| + 1) * |Δ p₀.1 p₀.2| + qdot p₀.2.1 V₂ + qdot p₀.1.1 V₁) := by
            rw [← integral_mul_const]
            have h3 := integral_mono (hint1.mul_const _) (integrable_const (μ := su2Haar) _) fun u₂ => by
              have ht_le : t * Δ u₁ u₂ ≤ (|s| + 1) * |Δ u₁ u₂| := by
                calc t * Δ u₁ u₂ ≤ |t * Δ u₁ u₂| := le_abs_self _
                  _ = |t| * |Δ u₁ u₂| := abs_mul t _
                  _ ≤ (|s| + 1) * |Δ u₁ u₂| := mul_le_mul_of_nonneg_right hta (abs_nonneg _)
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
                mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← add_assoc]
              have hle1 : |G u₁ u₂ * Δ u₁ u₂| * Real.exp (ϕs t u₁ u₂ + qdot u₂.1 V₂ + qdot u₁.1 V₁) ≤
                  |G u₁ u₂ * Δ u₁ u₂| * Real.exp (ϕ₀ u₁ u₂ + (|s| + 1) * |Δ u₁ u₂| + qdot u₂.1 V₂ + qdot u₁.1 V₁) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [ϕs]; linarith)) (abs_nonneg _)
              exact hle1.trans (hp₀ (Set.mem_univ (u₁, u₂)))
            simpa only [integral_const, probReal_univ, one_smul] using h3
          exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
        exact hnum_le)
      (integrable_const (μ := su2Haar) K)
      (Filter.Eventually.of_forall fun u₁ t _ => (hinner t u₁).mul_const (Real.exp (qdot u₁.1 V₁)))
    exact h.2
  -- Quotient derivative & covariance bound at every `s ∈ [0, 1]`:
  let Q : ℝ → ℝ := fun s => N s / D s
  have hQ0 : Q 0 = tiltedExpect2 V₁ V₂ ϕ₀ h := by
    dsimp only [Q, N, D, tiltedExpect2, ϕs]; simp
  have hQ1 : Q 1 = tiltedExpect2 V₁ V₂ ϕ₁ h := by
    dsimp only [Q, N, D, tiltedExpect2, ϕs, Δ]; simp
  let Cbd : ℝ := B * Real.exp osc * Real.sqrt ((L₁ ^ 2 + L₂ ^ 2) / 3)
  have hQ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt Q ((N' s * D s - N s * D' s) / (D s) ^ 2) s ∧
      |(N' s * D s - N s * D' s) / (D s) ^ 2| ≤ Cbd := by
    intro s hs
    have hNd := hderiv_param h hh_c s
    have hDd : HasDerivAt D (D' s) s := by
      have h1 := hderiv_param (fun _ _ => (1 : ℝ)) continuous_const s
      simpa only [one_mul] using h1
    refine ⟨hNd.div hDd (hD_pos s).ne', ?_⟩
    -- Covariance identity: `(N' D - N D') / D² = E_{ν_s}[(h - c_h) * Δ]` where `c_h = su2Expect2 V₁ V₂ h`!
    -- Wait: centering `h` by ANY constant `c` doesn't change `Cov_{ν_s}(h, Δ) = E_{ν_s}[(h - Q s) * Δ]`,
    -- AND by Cauchy-Schwarz `|E_{ν_s}[(h - Q s) * Δ]| ≤ √(E_{ν_s}[(h - Q s)²]) * √(E_{ν_s}[Δ²])`,
    -- AND `E_{ν_s}[(h - Q s)²] ≤ E_{ν_s}[(h - c_h)²]`!
    set c_h : ℝ := su2Expect2 V₁ V₂ h
    have hcov_eq : (N' s * D s - N s * D' s) / (D s) ^ 2 =
        su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂)) / D s := by
      have hsub_id : su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂)) =
          N' s - Q s * D' s := by
        have hrew : (fun u₁ u₂ => (h u₁ u₂ - Q s) * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂)) =
            fun u₁ u₂ => h u₁ u₂ * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂) +
              (-Q s) * (Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂)) := by funext u₁ u₂; ring
        rw [hrew, su2Expect2_add V₁ V₂ ((hh_c.mul hΔ_c).mul (hϕs_c s).rexp)
          (continuous_const.mul (hΔ_c.mul (hϕs_c s).rexp)), su2Expect2_const_mul]
        dsimp only [N', D']; ring
      rw [hsub_id]; dsimp only [Q]; field_simp [(hD_pos s).ne']
    -- Density upper bound: `exp (ϕs s u₁ u₂) / D s ≤ exp osc`!
    have hosc_s : ∀ u₁ u₂ u₁' u₂' : SU2, ϕs s u₁ u₂ - ϕs s u₁' u₂' ≤ osc := fun u₁ u₂ u₁' u₂' => by
      have hrew : ϕs s u₁ u₂ - ϕs s u₁' u₂' =
          (1 - s) * (ϕ₀ u₁ u₂ - ϕ₀ u₁' u₂') + s * (ϕ₁ u₁ u₂ - ϕ₁ u₁' u₂') := by
        dsimp only [ϕs, Δ]; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left (hϕ₀_osc u₁ u₂ u₁' u₂') (by linarith [hs.2] : 0 ≤ 1 - s)
      have h2 := mul_le_mul_of_nonneg_left (hϕ₁_osc u₁ u₂ u₁' u₂') hs.1
      linarith
    have hdens_le : ∀ u₁ u₂ : SU2, Real.exp (ϕs s u₁ u₂) ≤ Real.exp osc * D s := fun u₁ u₂ => by
      dsimp only [D]
      rw [← su2Expect2_const_mul, ← su2Expect2_const V₁ V₂ (Real.exp (ϕs s u₁ u₂))]
      refine su2Expect2_mono V₁ V₂ continuous_const (continuous_const.mul (hϕs_c s).rexp) fun u₁' u₂' => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hosc_s u₁ u₂ u₁' u₂'])
    -- Variance bound `E_{ν_s}[(h - Q s)²] ≤ E_{ν_s}[(h - c_h)²] ≤ exp osc * (L₁² + L₂²) / 3`:
    have hvar_h_le : su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂)) / D s ≤
        Real.exp osc * ((L₁ ^ 2 + L₂ ^ 2) / 3) := by
      have hmin : su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂)) ≤
          su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - c_h) ^ 2 * Real.exp (ϕs s u₁ u₂)) := by
        have hdiff_id : su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - c_h) ^ 2 * Real.exp (ϕs s u₁ u₂)) =
            su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂)) +
              (Q s - c_h) ^ 2 * D s := by
          have hrew : (fun u₁ u₂ => (h u₁ u₂ - c_h) ^ 2 * Real.exp (ϕs s u₁ u₂)) =
              fun u₁ u₂ => ((h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂) +
                (2 * (Q s - c_h)) * ((h u₁ u₂ - Q s) * Real.exp (ϕs s u₁ u₂))) +
                (Q s - c_h) ^ 2 * Real.exp (ϕs s u₁ u₂) := by funext u₁ u₂; ring
          rw [hrew, su2Expect2_add V₁ V₂
              ((((hh_c.sub continuous_const).pow 2).mul (hϕs_c s).rexp).add
                (continuous_const.mul ((hh_c.sub continuous_const).mul (hϕs_c s).rexp)))
              (continuous_const.mul (hϕs_c s).rexp),
            su2Expect2_add V₁ V₂
              (((hh_c.sub continuous_const).pow 2).mul (hϕs_c s).rexp)
              (continuous_const.mul ((hh_c.sub continuous_const).mul (hϕs_c s).rexp)),
            su2Expect2_const_mul, su2Expect2_const_mul]
          have hzero : su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) * Real.exp (ϕs s u₁ u₂)) = 0 := by
            have hrew2 : (fun u₁ u₂ => (h u₁ u₂ - Q s) * Real.exp (ϕs s u₁ u₂)) =
                fun u₁ u₂ => h u₁ u₂ * Real.exp (ϕs s u₁ u₂) + (-Q s) * Real.exp (ϕs s u₁ u₂) := by
              funext u₁ u₂; ring
            rw [hrew2, su2Expect2_add V₁ V₂ (hh_c.mul (hϕs_c s).rexp)
              (continuous_const.mul (hϕs_c s).rexp), su2Expect2_const_mul]
            change N s + -Q s * D s = 0
            dsimp only [Q]; field_simp [(hD_pos s).ne']; ring
          rw [hzero]; dsimp only [D]; ring
        have hnn : 0 ≤ (Q s - c_h) ^ 2 * D s := mul_nonneg (sq_nonneg _) (hD_pos s).le
        linarith
      have hpoin := su2_vmf_poincare_prod2 V₁ V₂ hL₁ hL₂ hlip1 hlip2
      have hcomp : su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - c_h) ^ 2 * Real.exp (ϕs s u₁ u₂)) ≤
          (Real.exp osc * D s) * su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - c_h) ^ 2) := by
        rw [← su2Expect2_const_mul]
        refine su2Expect2_mono V₁ V₂ (((hh_c.sub continuous_const).pow 2).mul (hϕs_c s).rexp)
          (continuous_const.mul ((hh_c.sub continuous_const).pow 2)) fun u₁ u₂ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hdens_le u₁ u₂) (sq_nonneg (h u₁ u₂ - c_h))
        linarith
      rw [div_le_iff₀ (hD_pos s)]
      calc su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂))
          ≤ (Real.exp osc * D s) * su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - c_h) ^ 2) := hmin.trans hcomp
        _ ≤ (Real.exp osc * D s) * ((L₁ ^ 2 + L₂ ^ 2) / 3) :=
            mul_le_mul_of_nonneg_left hpoin (mul_nonneg (Real.exp_pos _).le (hD_pos s).le)
        _ = Real.exp osc * ((L₁ ^ 2 + L₂ ^ 2) / 3) * D s := by ring
    -- Second-moment bound `E_{ν_s}[Δ²] ≤ exp osc * B²`:
    have hvar_Δ_le : su2Expect2 V₁ V₂ (fun u₁ u₂ => (Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂)) / D s ≤
        Real.exp osc * B ^ 2 := by
      have hcomp : su2Expect2 V₁ V₂ (fun u₁ u₂ => (Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂)) ≤
          (Real.exp osc * D s) * su2Expect2 V₁ V₂ (fun u₁ u₂ => (Δ u₁ u₂) ^ 2) := by
        rw [← su2Expect2_const_mul]
        refine su2Expect2_mono V₁ V₂ ((hΔ_c.pow 2).mul (hϕs_c s).rexp)
          (continuous_const.mul (hΔ_c.pow 2)) fun u₁ u₂ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hdens_le u₁ u₂) (sq_nonneg (Δ u₁ u₂))
        linarith
      rw [div_le_iff₀ (hD_pos s)]
      calc su2Expect2 V₁ V₂ (fun u₁ u₂ => (Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂))
          ≤ (Real.exp osc * D s) * su2Expect2 V₁ V₂ (fun u₁ u₂ => (Δ u₁ u₂) ^ 2) := hcomp
        _ ≤ (Real.exp osc * D s) * B ^ 2 :=
            mul_le_mul_of_nonneg_left hΔ_l2 (mul_nonneg (Real.exp_pos _).le (hD_pos s).le)
        _ = Real.exp osc * B ^ 2 * D s := by ring
    -- Cauchy–Schwarz via quadratic discriminant `∀ t, 0 ≤ E_{ν_s}[(t (h - Q s) + Δ)²]`:
    set Eh2 : ℝ := su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂)) / D s
    set EΔ2 : ℝ := su2Expect2 V₁ V₂ (fun u₁ u₂ => (Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂)) / D s
    set EhΔ : ℝ := su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂)) / D s
    have hEh2_nn : 0 ≤ Eh2 := div_nonneg
      (su2Expect2_nonneg V₁ V₂ (((hh_c.sub continuous_const).pow 2).mul (hϕs_c s).rexp)
        fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hD_pos s).le
    have hEΔ2_nn : 0 ≤ EΔ2 := div_nonneg
      (su2Expect2_nonneg V₁ V₂ ((hΔ_c.pow 2).mul (hϕs_c s).rexp)
        fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hD_pos s).le
    have hcs_sq : EhΔ ^ 2 ≤ Eh2 * EΔ2 := by
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Eh2 + 2 * t * EhΔ + EΔ2 := by
        intro t
        have hnn := su2Expect2_nonneg V₁ V₂
          (F := fun u₁ u₂ => (t * (h u₁ u₂ - Q s) + Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂))
          ((((continuous_const.mul (hh_c.sub continuous_const)).add hΔ_c).pow 2).mul (hϕs_c s).rexp)
          fun u₁ u₂ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        have hrew : (fun u₁ u₂ => (t * (h u₁ u₂ - Q s) + Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂)) =
            fun u₁ u₂ => (t ^ 2 * ((h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂)) +
              (2 * t) * ((h u₁ u₂ - Q s) * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂))) +
              (Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂) := by funext u₁ u₂; ring
        rw [hrew, su2Expect2_add V₁ V₂
            ((continuous_const.mul (((hh_c.sub continuous_const).pow 2).mul (hϕs_c s).rexp)).add
              (continuous_const.mul (((hh_c.sub continuous_const).mul hΔ_c).mul (hϕs_c s).rexp)))
            ((hΔ_c.pow 2).mul (hϕs_c s).rexp),
          su2Expect2_add V₁ V₂
            (continuous_const.mul (((hh_c.sub continuous_const).pow 2).mul (hϕs_c s).rexp))
            (continuous_const.mul (((hh_c.sub continuous_const).mul hΔ_c).mul (hϕs_c s).rexp)),
          su2Expect2_const_mul, su2Expect2_const_mul] at hnn
        have hdiv := div_nonneg hnn (hD_pos s).le
        have heq : (t ^ 2 * su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) ^ 2 * Real.exp (ϕs s u₁ u₂)) +
            2 * t * su2Expect2 V₁ V₂ (fun u₁ u₂ => (h u₁ u₂ - Q s) * Δ u₁ u₂ * Real.exp (ϕs s u₁ u₂)) +
            su2Expect2 V₁ V₂ (fun u₁ u₂ => (Δ u₁ u₂) ^ 2 * Real.exp (ϕs s u₁ u₂))) / D s =
            t ^ 2 * Eh2 + 2 * t * EhΔ + EΔ2 := by dsimp only [Eh2, EhΔ, EΔ2]; ring
        linarith
      rcases hEh2_nn.eq_or_lt with h0 | hpos
      · have h0' : Eh2 = 0 := h0.symm
        by_contra hlt; push Not at hlt
        rw [h0', zero_mul] at hlt
        have hne : EhΔ ≠ 0 := fun h => by rw [h] at hlt; norm_num at hlt
        have := hquad (-(EΔ2 + 1) / (2 * EhΔ))
        rw [h0', mul_zero, zero_add] at this
        have hsimp : 2 * (-(EΔ2 + 1) / (2 * EhΔ)) * EhΔ = -(EΔ2 + 1) := by field_simp [hne]
        linarith
      · have := hquad (-EhΔ / Eh2)
        have hsimp : (-EhΔ / Eh2) ^ 2 * Eh2 + 2 * (-EhΔ / Eh2) * EhΔ + EΔ2 =
            (Eh2 * EΔ2 - EhΔ ^ 2) / Eh2 := by field_simp [hpos.ne']; ring
        rw [hsimp, div_nonneg_iff] at this
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    rw [hcov_eq]
    have hprod_le : EhΔ ^ 2 ≤ Cbd ^ 2 := by
      have h1 : Eh2 * EΔ2 ≤ (Real.exp osc * ((L₁ ^ 2 + L₂ ^ 2) / 3)) * (Real.exp osc * B ^ 2) :=
        mul_le_mul hvar_h_le hvar_Δ_le hEΔ2_nn (by positivity)
      have h2 : (Real.exp osc * ((L₁ ^ 2 + L₂ ^ 2) / 3)) * (Real.exp osc * B ^ 2) = Cbd ^ 2 := by
        dsimp only [Cbd]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    have hle := sq_le_sq.mp hprod_le
    rw [abs_of_nonneg (show 0 ≤ Cbd by dsimp only [Cbd]; positivity)] at hle
    exact hle
  -- Apply MVT on `[0, 1]`:
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hQ_deriv s hs).1.hasDerivWithinAt)
    (fun s hs => by simpa only [Real.norm_eq_abs] using (hQ_deriv s hs).2)
    (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hQ1, hQ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

end Tilted2

/-! ## 4. Exact Non-Additive 4-Link Plaquette Sensitivity Theorem on Literal `SU(2)⁴` -/

section Plaq4NonAdditive

/-- Exact `L²` non-additive inner-link coefficient `A_{L²}(β, M) = (M β² / 4) √((1/4 + (3/4) M₂(M β)²) exp(M β²) / 3)`. -/
def plaqAL2 (β M : ℝ) : ℝ :=
  (M * β ^ 2 / 4) *
    Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * Real.exp (M * β ^ 2) / 3)

/-- Exact `L²` per-indirect-link sensitivity coefficient `c_ind^{L²}(β, M)`:
satisfies `1 + 3 * plaqIndL2 β M = 1 + β/4 + √2 * plaqAL2 β M * (1 + β/4)`,
so `d_ext * β * plaqW1Coeff β M * (1 + 3 * plaqIndL2 β M) = plaqNonAddLoadL2 β d_ext M`! -/
def plaqIndL2 (β M : ℝ) : ℝ :=
  β / 12 + (Real.sqrt 2 / 3) * plaqAL2 β M * (1 + β / 4)

lemma plaqNonAddLoadL2_eq_ind (β d_ext M : ℝ) (hβ : 0 ≤ β) (hM : 0 ≤ M) :
    d_ext * β * plaqW1Coeff β M * (1 + 3 * plaqIndL2 β M) = plaqNonAddLoadL2 β d_ext M := by
  unfold plaqNonAddLoadL2 plaqIndL2 plaqAL2
  have hsq2 : Real.sqrt 2 *
      Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * Real.exp (M * β ^ 2) / 3) =
      Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * 2 * Real.exp (M * β ^ 2) / 3) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hM2 := M2UB_nonneg (h := M * β)
  have _ := hβ; have _ := hM; have _ := hM2
  calc d_ext * β * plaqW1Coeff β M *
        (1 + 3 * (β / 12 + Real.sqrt 2 / 3 *
          (M * β ^ 2 / 4 * Real.sqrt ((1 / 4 + 3 / 4 * M2UB (M * β) ^ 2) * Real.exp (M * β ^ 2) / 3)) *
          (1 + β / 4)))
      = d_ext * β * plaqW1Coeff β M *
        (1 + β / 4 + (M * β ^ 2 / 4) *
          (Real.sqrt 2 * Real.sqrt ((1 / 4 + 3 / 4 * M2UB (M * β) ^ 2) * Real.exp (M * β ^ 2) / 3)) *
          (1 + β / 4)) := by ring
    _ = d_ext * β * plaqW1Coeff β M *
        (1 + β / 4 + (M * β ^ 2 / 4) *
          Real.sqrt ((1 / 4 + 3 / 4 * M2UB (M * β) ^ 2) * 2 * Real.exp (M * β ^ 2) / 3) *
          (1 + β / 4)) := by rw [hsq2]

/-- **Exact Quadratic-Chord Inequality for 3-Way Minimum**:
For EVERY `v₁ ≥ v₂ ≥ v₃ ≥ 0` and EVERY `0 ≤ β ≤ 1`, `0 ≤ A` satisfying
`(3 - √2 * (1 + β / 4)) * A ≤ β / 4`:
  `(β / 4) * v₃ + A * √((v₁ + (β / 4) * v₃)² + (v₂ + (β / 4) * v₃)²)`
  `≤ (β / 12 + (√2 / 3) * A * (1 + β / 4)) * (v₁ + v₂ + v₃)`! -/
theorem three_way_min_chord_bound {v₁ v₂ v₃ β A : ℝ}
    (hv₃ : 0 ≤ v₃) (h23 : v₃ ≤ v₂) (h12 : v₂ ≤ v₁)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hA0 : 0 ≤ A)
    (hdom : (3 - Real.sqrt 2 * (1 + β / 4)) * A ≤ β / 4) :
    (β / 4) * v₃ + A * Real.sqrt ((v₁ + (β / 4) * v₃) ^ 2 + (v₂ + (β / 4) * v₃) ^ 2) ≤
      (β / 12 + (Real.sqrt 2 / 3) * A * (1 + β / 4)) * (v₁ + v₂ + v₃) := by
  set S : ℝ := v₁ + v₂ + v₃
  rcases (show 0 ≤ S by linarith).eq_or_lt with hS0 | hSpos
  · have hz1 : v₁ = 0 := by linarith
    have hz2 : v₂ = 0 := by linarith
    have hz3 : v₃ = 0 := by linarith
    simp [hz1, hz2, hz3, ← hS0]
  · -- Normalize `x = v₃ / S ∈ [0, 1/3]`, `a = v₁ / S`, `b = v₂ / S`:
    set x : ℝ := v₃ / S
    have hx0 : 0 ≤ x := div_nonneg hv₃ hSpos.le
    have hx3 : x ≤ 1 / 3 := by
      dsimp only [x]; rw [div_le_iff₀ hSpos]; linarith
    -- Prove `√((v₁ + (β/4)v₃)² + (v₂ + (β/4)v₃)²) ≤ S * (1 - (3 - √2 (1 + β/4)) x)`:
    set c : ℝ := 3 - Real.sqrt 2 * (1 + β / 4)
    have hsq2_lo : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsq2_hi : Real.sqrt 2 ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hc_pos : 0 ≤ c := by dsimp only [c]; nlinarith
    have hc_le : c ≤ 16 / 10 := by dsimp only [c]; nlinarith
    have hL_nn : 0 ≤ S * (1 - c * x) := mul_nonneg hSpos.le (by nlinarith)
    -- Step A: `v₁² + v₂² ≤ (S - v₃)² - 2 v₃ (S - 2 v₃) = S² (1 - 4 x + 5 x²)`!
    have hvv : v₁ ^ 2 + v₂ ^ 2 ≤ S ^ 2 * (1 - 4 * x + 5 * x ^ 2) := by
      have h12sum : v₁ + v₂ = S - v₃ := by dsimp only [S]; ring
      have hv3_eq : v₃ = S * x := by dsimp only [x]; field_simp [hSpos.ne']
      have hprod_ge : v₃ * (S - 2 * v₃) ≤ v₁ * v₂ := by
        -- `v₁ * v₂ - v₃ * (v₁ + v₂ - v₃) = (v₁ - v₃) * (v₂ - v₃) ≥ 0`!
        have hfact : v₁ * v₂ - v₃ * (S - 2 * v₃) = (v₁ - v₃) * (v₂ - v₃) := by
          dsimp only [S]; ring
        have hnn : 0 ≤ (v₁ - v₃) * (v₂ - v₃) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hexp : v₁ ^ 2 + v₂ ^ 2 = (S - v₃) ^ 2 - 2 * (v₁ * v₂) := by dsimp only [S]; ring
      calc v₁ ^ 2 + v₂ ^ 2 = (S - v₃) ^ 2 - 2 * (v₁ * v₂) := hexp
        _ ≤ (S - v₃) ^ 2 - 2 * (v₃ * (S - 2 * v₃)) := by linarith
        _ = (S - S * x) ^ 2 - 2 * ((S * x) * (S - 2 * (S * x))) := by rw [hv3_eq]
        _ = S ^ 2 * (1 - 4 * x + 5 * x ^ 2) := by ring
    -- Step B: `(v₁ + (β/4)v₃)² + (v₂ + (β/4)v₃)² ≤ S² * (1 - c * x)²`!
    have hrad_le : (v₁ + (β / 4) * v₃) ^ 2 + (v₂ + (β / 4) * v₃) ^ 2 ≤ (S * (1 - c * x)) ^ 2 := by
      have hv3_eq : v₃ = S * x := by dsimp only [x]; field_simp [hSpos.ne']
      have h12sum : v₁ + v₂ = S * (1 - x) := by
        have : v₁ + v₂ = S - v₃ := by dsimp only [S]; ring
        rw [this, hv3_eq]; ring
      have hexp : (v₁ + (β / 4) * v₃) ^ 2 + (v₂ + (β / 4) * v₃) ^ 2 =
          (v₁ ^ 2 + v₂ ^ 2) + (β / 2) * v₃ * (v₁ + v₂) + (β ^ 2 / 8) * v₃ ^ 2 := by ring
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpoly_id : (1 - c * x) ^ 2 -
          ((1 - 4 * x + 5 * x ^ 2) + (β / 2) * x * (1 - x) + (β ^ 2 / 8) * x ^ 2) =
          x * (1 / 3 - x) * ((5 - β / 2 + β ^ 2 / 8) - c ^ 2) := by
        have hlin_coeff : -2 * c + (4 - β / 2) = (1 / 3) * ((5 - β / 2 + β ^ 2 / 8) - c ^ 2) := by
          have hc2 : c ^ 2 = 9 - 6 * Real.sqrt 2 * (1 + β / 4) + 2 * (1 + β / 4) ^ 2 := by
            dsimp only [c]; linear_combination (1 + β / 4) ^ 2 * hsq2_sq
          rw [hc2]; dsimp only [c]; ring
        linear_combination x * hlin_coeff
      have hα_nn : 0 ≤ (5 - β / 2 + β ^ 2 / 8) - c ^ 2 := by
        have hc2_le : c ^ 2 ≤ (16 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hc_pos hc_le 2
        have hsqb : 0 ≤ β ^ 2 := sq_nonneg β
        linarith
      have hdiff_nn : 0 ≤ (1 - c * x) ^ 2 -
          ((1 - 4 * x + 5 * x ^ 2) + (β / 2) * x * (1 - x) + (β ^ 2 / 8) * x ^ 2) := by
        rw [hpoly_id]; exact mul_nonneg (mul_nonneg hx0 (by linarith)) hα_nn
      have hmul := mul_le_mul_of_nonneg_left hdiff_nn (sq_nonneg S)
      calc (v₁ + (β / 4) * v₃) ^ 2 + (v₂ + (β / 4) * v₃) ^ 2
          = (v₁ ^ 2 + v₂ ^ 2) + (β / 2) * v₃ * (v₁ + v₂) + (β ^ 2 / 8) * v₃ ^ 2 := hexp
        _ ≤ S ^ 2 * (1 - 4 * x + 5 * x ^ 2) + (β / 2) * (S * x) * (S * (1 - x)) + (β ^ 2 / 8) * (S * x) ^ 2 := by
            rw [h12sum, hv3_eq]; linarith [hvv]
        _ = S ^ 2 * ((1 - 4 * x + 5 * x ^ 2) + (β / 2) * x * (1 - x) + (β ^ 2 / 8) * x ^ 2) := by ring
        _ ≤ S ^ 2 * (1 - c * x) ^ 2 := by linarith
        _ = (S * (1 - c * x)) ^ 2 := by ring
    have hsqrt_le : Real.sqrt ((v₁ + (β / 4) * v₃) ^ 2 + (v₂ + (β / 4) * v₃) ^ 2) ≤ S * (1 - c * x) :=
      (Real.sqrt_le_left hL_nn).mpr hrad_le
    -- Step C: Linear in `x ∈ [0, 1/3]`, bounded by `x = 1/3` via `hdom`:
    have hv3_eq : v₃ = S * x := by dsimp only [x]; field_simp [hSpos.ne']
    have hlin_id : (β / 12 + (Real.sqrt 2 / 3) * A * (1 + β / 4)) * S -
        ((β / 4) * (S * x) + A * (S * (1 - c * x))) =
        S * (1 / 3 - x) * (β / 4 - c * A) := by
      dsimp only [c]; ring
    have hstep1 : (β / 4) * v₃ + A * Real.sqrt ((v₁ + (β / 4) * v₃) ^ 2 + (v₂ + (β / 4) * v₃) ^ 2) ≤
        (β / 4) * (S * x) + A * (S * (1 - c * x)) := by
      rw [← hv3_eq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_le hA0)
    have hstep2 : 0 ≤ S * (1 / 3 - x) * (β / 4 - c * A) :=
      mul_nonneg (mul_nonneg hSpos.le (by linarith)) (by linarith)
    linarith

/-- Verification that `(3 - √2 (1 + β / 4)) * plaqAL2 β 5 ≤ β / 4` holds for EVERY `0 ≤ β ≤ 31 / 100`! -/
theorem plaqAL2_dom_cert {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 31 / 100) :
    (3 - Real.sqrt 2 * (1 + β / 4)) * plaqAL2 β 5 ≤ β / 4 := by
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · unfold plaqAL2; norm_num
  · unfold plaqAL2
    have hsq2_lo : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h3m : 3 - Real.sqrt 2 * (1 + β / 4) ≤ 159 / 100 := by nlinarith
    have hM2_le : M2UB (5 * β) ≤ 12 / 100 := by
      have hm1 := M2UB_mono (by positivity : (0 : ℝ) ≤ 5 * β) (by linarith : 5 * β ≤ 155 / 100)
      refine hm1.trans ?_
      unfold M2UB
      have hsq : (253 / 100 : ℝ) ≤ Real.sqrt (4 + (155 / 100 : ℝ) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hsq_hi : Real.sqrt (4 + (155 / 100 : ℝ) ^ 2) ≤ 254 / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hden_pos : (0 : ℝ) < 2 + Real.sqrt (4 + (155 / 100 : ℝ) ^ 2) := by positivity
      have hdiv : 4 / (2 + (254 / 100 : ℝ)) ≤ 4 / (2 + Real.sqrt (4 + (155 / 100 : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
      linarith
    have hexp_le : Real.exp (5 * β ^ 2) ≤ 165 / 100 := by
      have hu : 5 * β ^ 2 ≤ 49 / 100 := by nlinarith
      refine (Real.exp_le_exp.mpr hu).trans ?_
      have hinv := exp_le_inv_poly3 (u := 49 / 100) (by norm_num) (by norm_num)
      refine hinv.trans (by norm_num)
    have hrad_le : (1 / 4 + (3 / 4) * (M2UB (5 * β)) ^ 2) * Real.exp (5 * β ^ 2) / 3 ≤
        (39 / 100 : ℝ) ^ 2 := by
      have hm2_nn : 0 ≤ M2UB (5 * β) := M2UB_nonneg
      have hm2_sq : (M2UB (5 * β)) ^ 2 ≤ (12 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hm2_nn hM2_le 2
      have hfac1 : 1 / 4 + (3 / 4) * (M2UB (5 * β)) ^ 2 ≤ 261 / 1000 := by nlinarith
      have hmul := mul_le_mul hfac1 hexp_le (Real.exp_pos _).le (by norm_num)
      linarith
    have hsqrt_le : Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (5 * β)) ^ 2) * Real.exp (5 * β ^ 2) / 3) ≤
        39 / 100 := (Real.sqrt_le_left (by norm_num)).mpr hrad_le
    have hAL_le : (5 * β ^ 2 / 4) *
        Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (5 * β)) ^ 2) * Real.exp (5 * β ^ 2) / 3) ≤
        (5 * β / 4) * (31 / 100) * (39 / 100) := by
      have h1 : 5 * β ^ 2 / 4 ≤ (5 * β / 4) * (31 / 100) := by nlinarith
      exact mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h3m_nn : 0 ≤ 3 - Real.sqrt 2 * (1 + β / 4) := by
      have hsq2_hi : Real.sqrt 2 ≤ 142 / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have hprod := mul_le_mul h3m hAL_le (by positivity) (by norm_num)
    nlinarith

/-- Generic inner-link 3-variable conditional expectation on `SU2³` for any unitary product `w u₀ x y`:
  `E_{w, u₀}[F] := E_{V₁, V₂}[E_{V₃ + β w(u₀, x, y)}[F(x, y, ·)] * Z(V₃ + β w(u₀, x, y))] / E_{V₁, V₂}[Z(V₃ + β w(u₀, x, y))]`. -/
def innerPlaqCond3 (β : ℝ) (V₁ V₂ V₃ : Fin 4 → ℝ) (w : SU2 → SU2 → SU2 → SU2)
    (F : SU2 → SU2 → SU2 → ℝ) (u₀ : SU2) : ℝ :=
  su2Expect2 V₁ V₂ (fun x y =>
      su2Expect (fun k => V₃ k + β * (w u₀ x y).1 k) (fun z => F x y z) *
        su2Z (fun k => V₃ k + β * (w u₀ x y).1 k)) /
    su2Expect2 V₁ V₂ (fun x y => su2Z (fun k => V₃ k + β * (w u₀ x y).1 k))

/-- Exact `innerPlaqCond3` chordal Lipschitz bound under ONE single-link `W₁ ≤ 1/4` hypothesis `hW1`! -/
theorem innerPlaqCond3_chordalLip {β M : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hW1 : ∀ (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) →
      |su2Expect V' f - su2Expect V f| ≤ (1 / 4) * L * Real.sqrt (qnormSq (fun k => V' k - V k)))
    {V₁ V₂ V₃ : Fin 4 → ℝ}
    (_hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β)
    (_hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (hV₃ : Real.sqrt (qnormSq V₃) ≤ M * β)
    {w : SU2 → SU2 → SU2 → SU2}
    (hw_c : Continuous (fun p : (SU2 × SU2) × SU2 => w p.1.1 p.1.2 p.2))
    (hw_d0 : ∀ u₀ u₀' x y : SU2, su2ChordDist (w u₀' x y) (w u₀ x y) = su2ChordDist u₀' u₀)
    (hw_dx : ∀ u₀ x x' y : SU2, su2ChordDist (w u₀ x' y) (w u₀ x y) = su2ChordDist x' x)
    (hw_dy : ∀ u₀ x y y' : SU2, su2ChordDist (w u₀ x y') (w u₀ x y) = su2ChordDist y' y)
    (hw_l2 : ∀ u₀ u₀' : SU2,
      su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (fun k => (w u₀' x y).1 k - (w u₀ x y).1 k)) ^ 2) ≤
        qnormSq V₃ * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2)
    {F : SU2 → SU2 → SU2 → ℝ} {vx vy vz : ℝ}
    (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hvz : 0 ≤ vz)
    (hFx : ∀ x x' y z, |F x y z - F x' y z| ≤ vx * su2ChordDist x x')
    (hFy : ∀ x y y' z, |F x y z - F x y' z| ≤ vy * su2ChordDist y y')
    (hFz : ∀ x y z z', |F x y z - F x y z'| ≤ vz * su2ChordDist z z')
    (u₀ u₀' : SU2) :
    |innerPlaqCond3 β V₁ V₂ V₃ w F u₀' - innerPlaqCond3 β V₁ V₂ V₃ w F u₀| ≤
      ((β / 4) * vz +
        plaqAL2 β M * Real.sqrt ((vx + (β / 4) * vz) ^ 2 + (vy + (β / 4) * vz) ^ 2)) *
        su2ChordDist u₀' u₀ := by
  let hfun : SU2 → SU2 → SU2 → ℝ := fun u x y =>
    su2Expect (fun k => V₃ k + β * (w u x y).1 k) (fun z => F x y z)
  let ϕfun : SU2 → SU2 → SU2 → ℝ := fun u x y =>
    Real.log (su2Z (fun k => V₃ k + β * (w u x y).1 k))
  -- Identify `innerPlaqCond3 ... u = tiltedExpect2 V₁ V₂ (ϕfun u) (hfun u)`:
  have hid : ∀ u : SU2, innerPlaqCond3 β V₁ V₂ V₃ w F u = tiltedExpect2 V₁ V₂ (ϕfun u) (hfun u) := fun u => by
    unfold innerPlaqCond3 tiltedExpect2 ϕfun hfun
    simp_rw [Real.exp_log (su2Z_pos_k _)]
  rw [hid u₀', hid u₀]
  -- Pointwise chordal shift of `hfun` in `u₀`, `x`, `y`:
  have hfield_diff : ∀ g₁ g₂ : SU2,
      Real.sqrt (qnormSq (fun k => (V₃ k + β * g₁.1 k) - (V₃ k + β * g₂.1 k))) =
        β * su2ChordDist g₁ g₂ := fun g₁ g₂ => by
    have hq : qnormSq (fun k => (V₃ k + β * g₁.1 k) - (V₃ k + β * g₂.1 k)) =
        β ^ 2 * qnormSq (fun k => g₁.1 k - g₂.1 k) := by unfold qnormSq qdot; ring
    rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]; rfl
  have hh_u0 : ∀ x y : SU2, |hfun u₀' x y - hfun u₀ x y| ≤ (β / 4) * vz * su2ChordDist u₀' u₀ := fun x y => by
    have h1 := hW1 (fun k => V₃ k + β * (w u₀ x y).1 k) (fun k => V₃ k + β * (w u₀' x y).1 k)
      hvz (hFz x y)
    rw [hfield_diff, hw_d0] at h1; linarith
  have hh_x : ∀ u x x' y : SU2, |hfun u x y - hfun u x' y| ≤ (vx + (β / 4) * vz) * su2ChordDist x x' := fun u x x' y => by
    have hF_c : ∀ a : SU2, Continuous (fun z : SU2 => F a y z) := fun a =>
      continuous_of_chordalLip_k hvz (hFz a y)
    have h1 : |su2Expect (fun k => V₃ k + β * (w u x y).1 k) (fun z => F x y z) -
        su2Expect (fun k => V₃ k + β * (w u x y).1 k) (fun z => F x' y z)| ≤
        vx * su2ChordDist x x' := by
      rw [← su2Expect_sub_k _ (hF_c x) (hF_c x')]
      exact abs_su2Expect_le_k _ ((hF_c x).sub (hF_c x')) fun z => hFx x x' y z
    have h2 := hW1 (fun k => V₃ k + β * (w u x' y).1 k) (fun k => V₃ k + β * (w u x y).1 k)
      hvz (hFz x' y)
    rw [hfield_diff, hw_dx] at h2
    have htri := abs_sub_le (hfun u x y)
      (su2Expect (fun k => V₃ k + β * (w u x y).1 k) (fun z => F x' y z)) (hfun u x' y)
    dsimp only [hfun] at htri ⊢
    linarith
  have hh_y : ∀ u x y y' : SU2, |hfun u x y - hfun u x y'| ≤ (vy + (β / 4) * vz) * su2ChordDist y y' := fun u x y y' => by
    have hF_c : ∀ b : SU2, Continuous (fun z : SU2 => F x b z) := fun b =>
      continuous_of_chordalLip_k hvz (hFz x b)
    have h1 : |su2Expect (fun k => V₃ k + β * (w u x y).1 k) (fun z => F x y z) -
        su2Expect (fun k => V₃ k + β * (w u x y).1 k) (fun z => F x y' z)| ≤
        vy * su2ChordDist y y' := by
      rw [← su2Expect_sub_k _ (hF_c y) (hF_c y')]
      exact abs_su2Expect_le_k _ ((hF_c y).sub (hF_c y')) fun z => hFy x y y' z
    have h2 := hW1 (fun k => V₃ k + β * (w u x y').1 k) (fun k => V₃ k + β * (w u x y).1 k)
      hvz (hFz x y')
    rw [hfield_diff, hw_dy] at h2
    have htri := abs_sub_le (hfun u x y)
      (su2Expect (fun k => V₃ k + β * (w u x y).1 k) (fun z => F x y' z)) (hfun u x y')
    dsimp only [hfun] at htri ⊢
    linarith
  -- Continuity of `ϕfun u` and `hfun u`:
  have hϕ_c : ∀ u : SU2, Continuous (fun p : SU2 × SU2 => ϕfun u p.1 p.2) := fun u => by
    have hZ_c : Continuous (fun p : SU2 × SU2 => su2Z (fun k => V₃ k + β * (w u p.1 p.2).1 k)) := by
      unfold su2Z
      have hint : Continuous (fun q : (SU2 × SU2) × SU2 =>
          Real.exp (qdot q.2.1 (fun k => V₃ k + β * (w u q.1.1 q.1.2).1 k))) := by
        unfold qdot
        have hw1 : Continuous (fun q : (SU2 × SU2) × SU2 => w u q.1.1 q.1.2) :=
          hw_c.comp ((continuous_const.prodMk (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst))
        have hterm : ∀ k : Fin 4, Continuous (fun q : (SU2 × SU2) × SU2 =>
            q.2.1 k * (V₃ k + β * (w u q.1.1 q.1.2).1 k)) := fun k =>
          ((continuous_su2_coord k).comp continuous_snd).mul
            (continuous_const.add (continuous_const.mul ((continuous_su2_coord k).comp hw1)))
        exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3) |>.rexp
      obtain ⟨q₀, _, hq₀⟩ := isCompact_univ.exists_isMaxOn
        (Set.univ_nonempty (α := (SU2 × SU2) × SU2)) hint.abs.continuousOn
      refine continuous_of_dominated (bound := fun _ : SU2 => |Real.exp (qdot q₀.2.1 (fun k => V₃ k + β * (w u q₀.1.1 q₀.1.2).1 k))|)
        (fun p => (hint.comp ((continuous_const (y := p)).prodMk continuous_id)).aestronglyMeasurable)
        (fun p => Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hq₀ (Set.mem_univ (p, z)))
        (integrable_const (μ := su2Haar) _)
        (Filter.Eventually.of_forall fun z => hint.comp (continuous_id.prodMk (continuous_const (y := z))))
    exact hZ_c.log fun p => (su2Z_pos_k _).ne'
  -- Piece 1: `|tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀') - tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀)| ≤ (β/4) vz * δ`
  have hh0_c : Continuous (fun p : SU2 × SU2 => hfun u₀ p.1 p.2) :=
    continuous_of_chordalLip2 (L₁ := vx + (β / 4) * vz) (L₂ := vy + (β / 4) * vz)
      (by positivity) (by positivity) (hh_x u₀) (hh_y u₀)
  have hh1_c : Continuous (fun p : SU2 × SU2 => hfun u₀' p.1 p.2) :=
    continuous_of_chordalLip2 (L₁ := vx + (β / 4) * vz) (L₂ := vy + (β / 4) * vz)
      (by positivity) (by positivity) (hh_x u₀') (hh_y u₀')
  have hpiece1 : |tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀') - tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀)| ≤
      (β / 4) * vz * su2ChordDist u₀' u₀ := by
    unfold tiltedExpect2
    set D1 : ℝ := su2Expect2 V₁ V₂ (fun x y => Real.exp (ϕfun u₀' x y))
    have hD1_pos : 0 < D1 := su2Expect2_exp_pos V₁ V₂ (hϕ_c u₀')
    rw [← sub_div, abs_div, abs_of_pos hD1_pos, div_le_iff₀ hD1_pos]
    have hsub : su2Expect2 V₁ V₂ (fun x y => hfun u₀' x y * Real.exp (ϕfun u₀' x y)) -
        su2Expect2 V₁ V₂ (fun x y => hfun u₀ x y * Real.exp (ϕfun u₀' x y)) =
        su2Expect2 V₁ V₂ (fun x y => (hfun u₀' x y - hfun u₀ x y) * Real.exp (ϕfun u₀' x y)) := by
      have hadd := su2Expect2_add V₁ V₂
        (F := fun x y => (hfun u₀' x y - hfun u₀ x y) * Real.exp (ϕfun u₀' x y))
        (G := fun x y => hfun u₀ x y * Real.exp (ϕfun u₀' x y))
        ((hh1_c.sub hh0_c).mul (hϕ_c u₀').rexp) (hh0_c.mul (hϕ_c u₀').rexp)
      have hrew : (fun x y => (hfun u₀' x y - hfun u₀ x y) * Real.exp (ϕfun u₀' x y) +
          hfun u₀ x y * Real.exp (ϕfun u₀' x y)) =
          fun x y => hfun u₀' x y * Real.exp (ϕfun u₀' x y) := by funext x y; ring
      rw [hrew] at hadd; linarith
    rw [hsub, abs_le]
    constructor
    · have hlo := su2Expect2_mono V₁ V₂
        (F := fun x y => -((β / 4) * vz * su2ChordDist u₀' u₀) * Real.exp (ϕfun u₀' x y))
        (G := fun x y => (hfun u₀' x y - hfun u₀ x y) * Real.exp (ϕfun u₀' x y))
        (continuous_const.mul (hϕ_c u₀').rexp)
        ((hh1_c.sub hh0_c).mul (hϕ_c u₀').rexp) fun x y => by
          have := (abs_le.mp (hh_u0 x y)).1
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      rw [su2Expect2_const_mul] at hlo; linarith
    · have hhi := su2Expect2_mono V₁ V₂
        (F := fun x y => (hfun u₀' x y - hfun u₀ x y) * Real.exp (ϕfun u₀' x y))
        (G := fun x y => ((β / 4) * vz * su2ChordDist u₀' u₀) * Real.exp (ϕfun u₀' x y))
        ((hh1_c.sub hh0_c).mul (hϕ_c u₀').rexp)
        (continuous_const.mul (hϕ_c u₀').rexp) fun x y => by
          have := (abs_le.mp (hh_u0 x y)).2
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      rw [su2Expect2_const_mul] at hhi; linarith
  -- Piece 2: `|tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀) - tiltedExpect2 V₁ V₂ (ϕfun u₀) (hfun u₀)|`:
  have hosc : ∀ (u x y x' y' : SU2), ϕfun u x y - ϕfun u x' y' ≤ M * β ^ 2 / 2 := fun u x y x' y' => by
    dsimp only [ϕfun]
    have h1 := (abs_le.mp (osc_log_su2Z_le V₃ hβ (w u x y) (w u x' y'))).2
    have h2 : β * Real.sqrt (qnormSq V₃) / 2 ≤ M * β ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_left hV₃ hβ; linarith
    linarith
  set B : ℝ := (M * β ^ 2 / 4) * Real.sqrt (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; have h1 := su2ChordDist_nonneg u₀' u₀; positivity
  have hΔ_l2 : su2Expect2 V₁ V₂ (fun x y => (ϕfun u₀' x y - ϕfun u₀ x y) ^ 2) ≤ B ^ 2 := by
    have hpt : ∀ x y : SU2, (ϕfun u₀' x y - ϕfun u₀ x y) ^ 2 ≤
        (β / 4) ^ 2 * (qdot V₃ (fun k => (w u₀' x y).1 k - (w u₀ x y).1 k)) ^ 2 := fun x y => by
      have h1 := (abs_log_su2Z_shift_le V₃ hβ (w u₀' x y) (w u₀ x y)).1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      exact hsq
    have hmono := su2Expect2_mono V₁ V₂ ((hϕ_c u₀').sub (hϕ_c u₀) |>.pow 2)
      (continuous_const.mul (by
        have hq : Continuous (fun p : SU2 × SU2 => qdot V₃ (fun k => (w u₀' p.1 p.2).1 k - (w u₀ p.1 p.2).1 k)) := by
          unfold qdot
          have hw' : Continuous (fun p : SU2 × SU2 => w u₀' p.1 p.2) :=
            hw_c.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
          have hw0 : Continuous (fun p : SU2 × SU2 => w u₀ p.1 p.2) :=
            hw_c.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
          have ht : ∀ k : Fin 4, Continuous (fun p : SU2 × SU2 => V₃ k * ((w u₀' p.1 p.2).1 k - (w u₀ p.1 p.2).1 k)) :=
            fun k => continuous_const.mul (((continuous_su2_coord k).comp hw').sub ((continuous_su2_coord k).comp hw0))
          exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
        exact hq.pow 2)) hpt
    rw [su2Expect2_const_mul] at hmono
    have hqV3 : qnormSq V₃ ≤ (M * β) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV₃ 2
      rwa [Real.sq_sqrt (qnormSq_nonneg V₃)] at h1
    have hBsq : B ^ 2 = (β / 4) ^ 2 * (M * β) ^ 2 *
        (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2 := by
      dsimp only [B]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hBsq]
    have hl2 := hw_l2 u₀ u₀'
    have hnn1 : 0 ≤ (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2 := by positivity
    calc su2Expect2 V₁ V₂ (fun x y => (ϕfun u₀' x y - ϕfun u₀ x y) ^ 2)
        ≤ (β / 4) ^ 2 * su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (fun k => (w u₀' x y).1 k - (w u₀ x y).1 k)) ^ 2) := hmono
      _ ≤ (β / 4) ^ 2 * (qnormSq V₃ * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hl2 (sq_nonneg _)
      _ ≤ (β / 4) ^ 2 * ((M * β) ^ 2 * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have := mul_le_mul_of_nonneg_right hqV3 hnn1; linarith
      _ = (β / 4) ^ 2 * (M * β) ^ 2 * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2 := by ring
  have hpiece2 := su2_tilted_expect2_shift_le V₁ V₂ (by positivity) (by positivity)
    (by positivity : 0 ≤ M * β ^ 2 / 2) hB_nn (hh_x u₀) (hh_y u₀) (hϕ_c u₀) (hϕ_c u₀')
    (hosc u₀) (hosc u₀') hΔ_l2
  -- Simplify `B * exp(M β² / 2) * √((L₁² + L₂²)/3) = plaqAL2 β M * √(L₁² + L₂²) * su2ChordDist u₀' u₀`:
  have hcomb2 : B * Real.exp (M * β ^ 2 / 2) *
      Real.sqrt (((vx + (β / 4) * vz) ^ 2 + (vy + (β / 4) * vz) ^ 2) / 3) =
      plaqAL2 β M * Real.sqrt ((vx + (β / 4) * vz) ^ 2 + (vy + (β / 4) * vz) ^ 2) *
        su2ChordDist u₀' u₀ := by
    unfold plaqAL2; dsimp only [B]
    have hexp_sq : Real.exp (M * β ^ 2 / 2) = Real.sqrt (Real.exp (M * β ^ 2)) := by
      rw [← Real.sqrt_sq (Real.exp_pos (M * β ^ 2 / 2)).le, sq, ← Real.exp_add]
      congr 2; ring
    rw [hexp_sq, Real.sqrt_div (by positivity)]
    have hprod_sqrt : Real.sqrt (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) *
        Real.sqrt (Real.exp (M * β ^ 2)) / Real.sqrt 3 =
        Real.sqrt ((1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * Real.exp (M * β ^ 2) / 3) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    rw [← hprod_sqrt]; ring
  calc |tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀') - tiltedExpect2 V₁ V₂ (ϕfun u₀) (hfun u₀)|
      = |(tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀') - tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀)) +
         (tiltedExpect2 V₁ V₂ (ϕfun u₀') (hfun u₀) - tiltedExpect2 V₁ V₂ (ϕfun u₀) (hfun u₀))| := by ring_nf
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ (β / 4) * vz * su2ChordDist u₀' u₀ +
        B * Real.exp (M * β ^ 2 / 2) *
          Real.sqrt (((vx + (β / 4) * vz) ^ 2 + (vy + (β / 4) * vz) ^ 2) / 3) :=
        add_le_add hpiece1 hpiece2
    _ = ((β / 4) * vz +
        plaqAL2 β M * Real.sqrt ((vx + (β / 4) * vz) ^ 2 + (vy + (β / 4) * vz) ^ 2)) *
        su2ChordDist u₀' u₀ := by rw [hcomb2]; ring

/-- Exact 4-link plaquette Gibbs expectation on literal `SU(2)⁴` (via iterated `su2Haar` integrals):
  `plaq4Expect β V₀ V₁ V₂ V₃ F` = `E[F(u₀, u₁, u₂, u₃)]` under
  `∝ exp(β * plaqTrace4 u₀ u₁ u₂ u₃ + ⟨u₀, V₀⟩ + ⟨u₁, V₁⟩ + ⟨u₂, V₂⟩ + ⟨u₃, V₃⟩) dsu2Haar⁴`. -/
def plaq4Expect (β : ℝ) (V₀ V₁ V₂ V₃ : Fin 4 → ℝ) (F : SU2 → SU2 → SU2 → SU2 → ℝ) : ℝ :=
  (∫ u₀ : SU2,
      su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => F u₀ u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) *
        Real.exp (qdot u₀.1 V₀) ∂su2Haar) /
    (∫ u₀ : SU2,
      su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) *
        Real.exp (qdot u₀.1 V₀) ∂su2Haar)

/-- Exact conditional expectation `g(u₀) = E_{V₁, V₂, V₃}[F(u₀, u₁, u₂, u₃) | u₀]` on literal `SU(2)³`. -/
def plaq3Cond (β : ℝ) (V₁ V₂ V₃ : Fin 4 → ℝ) (F : SU2 → SU2 → SU2 → SU2 → ℝ) (u₀ : SU2) : ℝ :=
  su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => F u₀ u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) /
    su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))

private lemma su2Expect_fubini (V₁ V₂ : Fin 4 → ℝ) {F : SU2 → SU2 → ℝ}
    (hF : Continuous (fun p : SU2 × SU2 => F p.1 p.2)) :
    su2Expect V₁ (fun u₁ => su2Expect V₂ (fun u₂ => F u₁ u₂)) =
      su2Expect V₂ (fun u₂ => su2Expect V₁ (fun u₁ => F u₁ u₂)) := by
  unfold su2Expect
  have h1 : (∫ u₁ : SU2, ((∫ u₂ : SU2, F u₁ u₂ * Real.exp (qdot u₂.1 V₂) ∂su2Haar) / su2Z V₂) *
      Real.exp (qdot u₁.1 V₁) ∂su2Haar) / su2Z V₁ =
      (∫ u₁ : SU2, ∫ u₂ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) * Real.exp (qdot u₂.1 V₂) ∂su2Haar ∂su2Haar) /
        (su2Z V₁ * su2Z V₂) := by
    have hrew : (fun u₁ : SU2 => ((∫ u₂ : SU2, F u₁ u₂ * Real.exp (qdot u₂.1 V₂) ∂su2Haar) / su2Z V₂) *
        Real.exp (qdot u₁.1 V₁)) =
        fun u₁ => (su2Z V₂)⁻¹ * (∫ u₂ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) * Real.exp (qdot u₂.1 V₂) ∂su2Haar) := by
      funext u₁
      have hpull : (∫ u₂ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) * Real.exp (qdot u₂.1 V₂) ∂su2Haar) =
          Real.exp (qdot u₁.1 V₁) * ∫ u₂ : SU2, F u₁ u₂ * Real.exp (qdot u₂.1 V₂) ∂su2Haar := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => by ring)
      rw [hpull]; ring
    rw [hrew, integral_const_mul]; field_simp [(su2Z_pos_k V₁).ne', (su2Z_pos_k V₂).ne']
  have h2 : (∫ u₂ : SU2, ((∫ u₁ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) ∂su2Haar) / su2Z V₁) *
      Real.exp (qdot u₂.1 V₂) ∂su2Haar) / su2Z V₂ =
      (∫ u₂ : SU2, ∫ u₁ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) * Real.exp (qdot u₂.1 V₂) ∂su2Haar ∂su2Haar) /
        (su2Z V₁ * su2Z V₂) := by
    have hrew : (fun u₂ : SU2 => ((∫ u₁ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) ∂su2Haar) / su2Z V₁) *
        Real.exp (qdot u₂.1 V₂)) =
        fun u₂ => (su2Z V₁)⁻¹ * (∫ u₁ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) * Real.exp (qdot u₂.1 V₂) ∂su2Haar) := by
      funext u₂
      have hpull : (∫ u₁ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) * Real.exp (qdot u₂.1 V₂) ∂su2Haar) =
          Real.exp (qdot u₂.1 V₂) * ∫ u₁ : SU2, F u₁ u₂ * Real.exp (qdot u₁.1 V₁) ∂su2Haar := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => by ring)
      rw [hpull]; ring
    rw [hrew, integral_const_mul]; field_simp [(su2Z_pos_k V₁).ne', (su2Z_pos_k V₂).ne']
  rw [h1, h2]
  congr 1
  have hint : Integrable (fun p : SU2 × SU2 =>
      F p.1 p.2 * Real.exp (qdot p.1.1 V₁) * Real.exp (qdot p.2.1 V₂)) (su2Haar.prod su2Haar) :=
    ((hF.mul ((continuous_qdot_su2 V₁).comp continuous_fst).rexp).mul
      ((continuous_qdot_su2 V₂).comp continuous_snd).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_integral_swap hint

private lemma su2_normTrace_mul_comm_k (a b : SU2) :
    SU2.normTrace (a * b) = SU2.normTrace (b * a) := by
  unfold SU2.normTrace; change SU2.qmul a.1 b.1 0 = SU2.qmul b.1 a.1 0; unfold SU2.qmul; ring

private lemma su2_normTrace_inv_k (a : SU2) : SU2.normTrace a⁻¹ = SU2.normTrace a := by
  unfold SU2.normTrace; change SU2.qconj a.1 0 = a.1 0; rfl

private lemma su2_normTrace_mul_inv_k (a b : SU2) : SU2.normTrace (a * b⁻¹) = qdot b.1 a.1 := by
  unfold SU2.normTrace; change SU2.qmul a.1 (SU2.qconj b.1) 0 = qdot b.1 a.1
  unfold SU2.qmul SU2.qconj qdot; ring

/-- Helper: `plaq3Cond` for a `u₀`-independent observable equals `innerPlaqCond3` for each of the 3 inner links! -/
private lemma plaq3Cond_eq_inner3 (β : ℝ) (V₁ V₂ V₃ : Fin 4 → ℝ) {F : SU2 → SU2 → SU2 → ℝ}
    (u₀ : SU2) :
    plaq3Cond β V₁ V₂ V₃ (fun _ u₁ u₂ u₃ => F u₁ u₂ u₃) u₀ =
      innerPlaqCond3 β V₁ V₂ V₃ (fun u x y => u * x * y⁻¹) F u₀ := by
  unfold plaq3Cond innerPlaqCond3 su2Expect3 su2Expect2
  have h1 : ∀ (u₁ u₂ : SU2),
      su2Expect V₃ (fun u₃ => F u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) =
        (su2Expect (fun k => V₃ k + β * (u₀ * u₁ * u₂⁻¹).1 k) (fun u₃ => F u₁ u₂ u₃) *
          su2Z (fun k => V₃ k + β * (u₀ * u₁ * u₂⁻¹).1 k)) / su2Z V₃ := fun u₁ u₂ => by
    unfold su2Expect
    rw [div_mul_cancel₀ _ (su2Z_pos_k _).ne']
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₃ => ?_)
    dsimp only
    rw [plaqTrace4_eq_qdot_u3, mul_assoc, ← Real.exp_add]
    have hq : β * qdot u₃.1 (u₀ * u₁ * u₂⁻¹).1 + qdot u₃.1 V₃ =
        qdot u₃.1 (fun k => V₃ k + β * (u₀ * u₁ * u₂⁻¹).1 k) := by unfold qdot; ring
    rw [hq]
  have h2 : ∀ (u₁ u₂ : SU2),
      su2Expect V₃ (fun u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) =
        su2Z (fun k => V₃ k + β * (u₀ * u₁ * u₂⁻¹).1 k) / su2Z V₃ := fun u₁ u₂ => by
    unfold su2Expect su2Z
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₃ => ?_)
    dsimp only
    rw [plaqTrace4_eq_qdot_u3, ← Real.exp_add]
    have hq : β * qdot u₃.1 (u₀ * u₁ * u₂⁻¹).1 + qdot u₃.1 V₃ =
        qdot u₃.1 (fun k => V₃ k + β * (u₀ * u₁ * u₂⁻¹).1 k) := by unfold qdot; ring
    rw [hq]
  simp_rw [h1, h2, div_eq_inv_mul (b := su2Z V₃), su2Expect_const_mul_k]
  field_simp [(su2Z_pos_k V₃).ne']

private lemma continuous_exp_plaqTrace4_u3 (β : ℝ) (u₀ u₁ u₂ : SU2) :
    Continuous (fun u₃ : SU2 => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) := by
  have hm : Continuous (fun u₃ : SU2 => u₀ * u₁ * u₂⁻¹ * u₃⁻¹) :=
    continuous_const.mul continuous_inv
  exact (continuous_const.mul ((continuous_su2_coord 0).comp hm)).rexp

private lemma continuous_exp_plaqTrace4_u23 (β : ℝ) (u₀ u₁ : SU2) :
    Continuous (fun p : SU2 × SU2 => Real.exp (β * plaqTrace4 u₀ u₁ p.1 p.2)) := by
  have hm : Continuous (fun p : SU2 × SU2 => u₀ * u₁ * p.1⁻¹ * p.2⁻¹) :=
    (continuous_const.mul continuous_fst.inv).mul continuous_snd.inv
  exact (continuous_const.mul ((continuous_su2_coord 0).comp hm)).rexp

private lemma su2Expect3_exp_plaqTrace4_pos {β : ℝ} (hβ0 : 0 ≤ β)
    (V₁ V₂ V₃ : Fin 4 → ℝ) (u₀ : SU2) :
    0 < su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) := by
  have htr_c : Continuous (fun p : (SU2 × SU2) × SU2 => Real.exp (β * plaqTrace4 u₀ p.1.1 p.1.2 p.2)) := by
    have hm : Continuous (fun p : (SU2 × SU2) × SU2 => u₀ * p.1.1 * p.1.2⁻¹ * p.2⁻¹) :=
      (((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
        (continuous_snd.comp continuous_fst).inv).mul continuous_snd.inv)
    exact (continuous_const.mul ((continuous_su2_coord 0).comp hm)).rexp
  have hc3 : Continuous (fun p : SU2 × SU2 => su2Expect V₃ fun u₃ => Real.exp (β * plaqTrace4 u₀ p.1 p.2 u₃)) :=
    continuous_su2Expect_param_k V₃ (X := SU2 × SU2) (H := fun p u₃ => Real.exp (β * plaqTrace4 u₀ p.1 p.2 u₃)) htr_c
  have hc2 : Continuous (fun u₁ : SU2 => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) :=
    continuous_su2Expect_param_k V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ fun u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) hc3
  have hlo : Real.exp (-β) ≤ su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) := by
    unfold su2Expect3
    have hm3 : ∀ u₁ u₂ : SU2, Real.exp (-β) ≤ su2Expect V₃ (fun u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) :=
      fun u₁ u₂ => by
        have h := su2Expect_mono_k V₃ (continuous_const (y := Real.exp (-β)))
          (continuous_exp_plaqTrace4_u3 β u₀ u₁ u₂) fun u₃ =>
          Real.exp_monotone (by
            have htr := (abs_le.mp (SU2.abs_normTrace_le_one (u₀ * u₁ * u₂⁻¹ * u₃⁻¹))).1
            unfold plaqTrace4; nlinarith)
        simpa [su2Expect_const_k] using h
    have hm2 : ∀ u₁ : SU2, Real.exp (-β) ≤ su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))) :=
      fun u₁ => by
        have h := su2Expect_mono_k V₂ (continuous_const (y := Real.exp (-β)))
          (continuous_su2Expect_param_k V₃ (X := SU2) (H := fun u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))
            (continuous_exp_plaqTrace4_u23 β u₀ u₁)) fun u₂ => hm3 u₁ u₂
        simpa [su2Expect_const_k] using h
    have hm := su2Expect_mono_k V₁ (continuous_const (y := Real.exp (-β))) hc2 fun u₁ => hm2 u₁
    simpa [su2Expect_const_k] using hm
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

private lemma plaq3Cond_eq_inner2 (β : ℝ) (V₁ V₂ V₃ : Fin 4 → ℝ) {F : SU2 → SU2 → SU2 → ℝ}
    (hF : Continuous (fun p : (SU2 × SU2) × SU2 => F p.1.1 p.1.2 p.2)) (u₀ : SU2) :
    plaq3Cond β V₁ V₂ V₃ (fun _ u₁ u₂ u₃ => F u₁ u₂ u₃) u₀ =
      innerPlaqCond3 β V₁ V₃ V₂ (fun u x y => y⁻¹ * u * x) (fun x y z => F x z y) u₀ := by
  unfold plaq3Cond innerPlaqCond3 su2Expect3 su2Expect2
  have hmap : ∀ u₁ : SU2, Continuous (fun p : SU2 × SU2 => ((u₁, p.1), p.2)) := fun u₁ =>
    ((continuous_const (y := u₁)).prodMk continuous_fst).prodMk continuous_snd
  have hswap_num : ∀ u₁ : SU2,
      su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => F u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))) =
        su2Expect V₃ (fun u₃ => su2Expect V₂ (fun u₂ => F u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))) := fun u₁ => by
    have h1 : Continuous (fun p : SU2 × SU2 => F u₁ p.1 p.2) := hF.comp (hmap u₁)
    have h2 : Continuous (fun p : SU2 × SU2 => Real.exp (β * plaqTrace4 u₀ u₁ p.1 p.2)) :=
      continuous_exp_plaqTrace4_u23 β u₀ u₁
    exact su2Expect_fubini V₂ V₃ (F := fun u₂ u₃ => F u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) (h1.mul h2)
  have hswap_den : ∀ u₁ : SU2,
      su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))) =
        su2Expect V₃ (fun u₃ => su2Expect V₂ (fun u₂ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))) := fun u₁ =>
    su2Expect_fubini V₂ V₃ (F := fun u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))
      (continuous_exp_plaqTrace4_u23 β u₀ u₁)
  simp_rw [hswap_num, hswap_den]
  have htr2 : ∀ u₁ u₂ u₃ : SU2, plaqTrace4 u₀ u₁ u₂ u₃ = qdot u₂.1 (u₃⁻¹ * u₀ * u₁).1 := fun u₁ u₂ u₃ => by
    unfold plaqTrace4
    rw [su2_normTrace_mul_comm_k, ← mul_assoc, ← mul_assoc, su2_normTrace_mul_inv_k]
  have h1 : ∀ u₁ u₃ : SU2,
      su2Expect V₂ (fun u₂ => F u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) =
        (su2Expect (fun k => V₂ k + β * (u₃⁻¹ * u₀ * u₁).1 k) (fun u₂ => F u₁ u₂ u₃) *
          su2Z (fun k => V₂ k + β * (u₃⁻¹ * u₀ * u₁).1 k)) / su2Z V₂ := fun u₁ u₃ => by
    unfold su2Expect
    rw [div_mul_cancel₀ _ (su2Z_pos_k _).ne']
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
    dsimp only
    rw [htr2, mul_assoc, ← Real.exp_add]
    have hq : β * qdot u₂.1 (u₃⁻¹ * u₀ * u₁).1 + qdot u₂.1 V₂ =
        qdot u₂.1 (fun k => V₂ k + β * (u₃⁻¹ * u₀ * u₁).1 k) := by unfold qdot; ring
    rw [hq]
  have h2 : ∀ u₁ u₃ : SU2,
      su2Expect V₂ (fun u₂ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) =
        su2Z (fun k => V₂ k + β * (u₃⁻¹ * u₀ * u₁).1 k) / su2Z V₂ := fun u₁ u₃ => by
    unfold su2Expect su2Z
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
    dsimp only
    rw [htr2, ← Real.exp_add]
    have hq : β * qdot u₂.1 (u₃⁻¹ * u₀ * u₁).1 + qdot u₂.1 V₂ =
        qdot u₂.1 (fun k => V₂ k + β * (u₃⁻¹ * u₀ * u₁).1 k) := by unfold qdot; ring
    rw [hq]
  simp_rw [h1, h2, div_eq_inv_mul (b := su2Z V₂), su2Expect_const_mul_k]
  field_simp [(su2Z_pos_k V₂).ne']

private lemma plaq3Cond_eq_inner1 (β : ℝ) (V₁ V₂ V₃ : Fin 4 → ℝ) {F : SU2 → SU2 → SU2 → ℝ}
    (hF : Continuous (fun p : (SU2 × SU2) × SU2 => F p.1.1 p.1.2 p.2)) (u₀ : SU2) :
    plaq3Cond β V₁ V₂ V₃ (fun _ u₁ u₂ u₃ => F u₁ u₂ u₃) u₀ =
      innerPlaqCond3 β V₂ V₃ V₁ (fun u x y => u⁻¹ * y * x) (fun x y z => F z x y) u₀ := by
  have htr_c : Continuous (fun p : (SU2 × SU2) × SU2 => Real.exp (β * plaqTrace4 u₀ p.1.1 p.1.2 p.2)) := by
    have hm : Continuous (fun p : (SU2 × SU2) × SU2 => u₀ * p.1.1 * p.1.2⁻¹ * p.2⁻¹) :=
      (((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
        (continuous_snd.comp continuous_fst).inv).mul continuous_snd.inv)
    exact (continuous_const.mul ((continuous_su2_coord 0).comp hm)).rexp
  unfold plaq3Cond innerPlaqCond3 su2Expect3 su2Expect2
  have hswap12 : ∀ (G : SU2 → SU2 → SU2 → ℝ),
      Continuous (fun p : (SU2 × SU2) × SU2 => G p.1.1 p.1.2 p.2) →
      su2Expect V₁ (fun u₁ => su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => G u₁ u₂ u₃))) =
      su2Expect V₂ (fun u₂ => su2Expect V₃ (fun u₃ => su2Expect V₁ (fun u₁ => G u₁ u₂ u₃))) := by
    intro G hG
    have hG3_c : Continuous (fun p : SU2 × SU2 => su2Expect V₃ (fun u₃ => G p.1 p.2 u₃)) :=
      continuous_su2Expect_param_k V₃ (X := SU2 × SU2) hG
    rw [su2Expect_fubini V₁ V₂ hG3_c]
    congr 1; funext u₂
    exact su2Expect_fubini V₁ V₃
      (hG.comp ((continuous_fst.prodMk (continuous_const (y := u₂))).prodMk continuous_snd))
  rw [hswap12 _ (hF.mul htr_c), hswap12 _ htr_c]
  have htr1 : ∀ u₁ u₂ u₃ : SU2, plaqTrace4 u₀ u₁ u₂ u₃ = qdot u₁.1 (u₀⁻¹ * u₃ * u₂).1 := fun u₁ u₂ u₃ => by
    unfold plaqTrace4
    rw [← su2_normTrace_inv_k]
    have hinv : (u₀ * u₁ * u₂⁻¹ * u₃⁻¹)⁻¹ = (u₃ * u₂ * u₁⁻¹) * u₀⁻¹ := by group
    rw [hinv, su2_normTrace_mul_comm_k, ← mul_assoc, ← mul_assoc, su2_normTrace_mul_inv_k]
  have h1 : ∀ u₂ u₃ : SU2,
      su2Expect V₁ (fun u₁ => F u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) =
        (su2Expect (fun k => V₁ k + β * (u₀⁻¹ * u₃ * u₂).1 k) (fun u₁ => F u₁ u₂ u₃) *
          su2Z (fun k => V₁ k + β * (u₀⁻¹ * u₃ * u₂).1 k)) / su2Z V₁ := fun u₂ u₃ => by
    unfold su2Expect
    rw [div_mul_cancel₀ _ (su2Z_pos_k _).ne']
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
    dsimp only
    rw [htr1, mul_assoc, ← Real.exp_add]
    have hq : β * qdot u₁.1 (u₀⁻¹ * u₃ * u₂).1 + qdot u₁.1 V₁ =
        qdot u₁.1 (fun k => V₁ k + β * (u₀⁻¹ * u₃ * u₂).1 k) := by unfold qdot; ring
    rw [hq]
  have h2 : ∀ u₂ u₃ : SU2,
      su2Expect V₁ (fun u₁ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃)) =
        su2Z (fun k => V₁ k + β * (u₀⁻¹ * u₃ * u₂).1 k) / su2Z V₁ := fun u₂ u₃ => by
    unfold su2Expect su2Z
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
    dsimp only
    rw [htr1, ← Real.exp_add]
    have hq : β * qdot u₁.1 (u₀⁻¹ * u₃ * u₂).1 + qdot u₁.1 V₁ =
        qdot u₁.1 (fun k => V₁ k + β * (u₀⁻¹ * u₃ * u₂).1 k) := by unfold qdot; ring
    rw [hq]
  simp_rw [h1, h2, div_eq_inv_mul (b := su2Z V₁), su2Expect_const_mul_k]
  field_simp [(su2Z_pos_k V₁).ne']

/-- Helper: chordal bi-invariance and inversion invariance on `SU2`, plus 2-way `qmul` linearity. -/
private lemma qmul_sub_left_k (a b c : Fin 4 → ℝ) :
    (fun k => SU2.qmul a c k - SU2.qmul b c k) = SU2.qmul (fun k => a k - b k) c := by
  funext k; fin_cases k <;> simp [SU2.qmul] <;> ring

private lemma qmul_sub_right_k (a b c : Fin 4 → ℝ) :
    (fun k => SU2.qmul a b k - SU2.qmul a c k) = SU2.qmul a (fun k => b k - c k) := by
  funext k; fin_cases k <;> simp [SU2.qmul] <;> ring

private lemma qmul_smul_left_k (s : ℝ) (a b : Fin 4 → ℝ) :
    SU2.qmul (fun k => s * a k) b = fun k => s * SU2.qmul a b k := by
  funext k; fin_cases k <;> simp [SU2.qmul] <;> ring

private lemma qmul_smul_right_k (s : ℝ) (a b : Fin 4 → ℝ) :
    SU2.qmul a (fun k => s * b k) = fun k => s * SU2.qmul a b k := by
  funext k; fin_cases k <;> simp [SU2.qmul] <;> ring

private lemma eq_of_su2ChordDist_eq_zero {u v : SU2} (h : su2ChordDist u v = 0) : u = v := by
  have hq0 : qnormSq (u.1 - v.1) = 0 := by
    have hs := Real.sq_sqrt (qnormSq_nonneg (u.1 - v.1))
    change su2ChordDist u v ^ 2 = _ at hs
    rw [h] at hs; linarith
  ext k
  unfold qnormSq qdot at hq0
  simp only [Pi.sub_apply] at hq0
  have h0' : u.1 0 - v.1 0 = 0 := by
    nlinarith [sq_nonneg (u.1 0 - v.1 0), sq_nonneg (u.1 1 - v.1 1),
      sq_nonneg (u.1 2 - v.1 2), sq_nonneg (u.1 3 - v.1 3)]
  have h1' : u.1 1 - v.1 1 = 0 := by
    nlinarith [sq_nonneg (u.1 0 - v.1 0), sq_nonneg (u.1 1 - v.1 1),
      sq_nonneg (u.1 2 - v.1 2), sq_nonneg (u.1 3 - v.1 3)]
  have h2' : u.1 2 - v.1 2 = 0 := by
    nlinarith [sq_nonneg (u.1 0 - v.1 0), sq_nonneg (u.1 1 - v.1 1),
      sq_nonneg (u.1 2 - v.1 2), sq_nonneg (u.1 3 - v.1 3)]
  have h3' : u.1 3 - v.1 3 = 0 := by
    nlinarith [sq_nonneg (u.1 0 - v.1 0), sq_nonneg (u.1 1 - v.1 1),
      sq_nonneg (u.1 2 - v.1 2), sq_nonneg (u.1 3 - v.1 3)]
  fin_cases k
  · exact sub_eq_zero.mp h0'
  · exact sub_eq_zero.mp h1'
  · exact sub_eq_zero.mp h2'
  · exact sub_eq_zero.mp h3'

private lemma su2ChordDist_inv_k (u v : SU2) : su2ChordDist u⁻¹ v⁻¹ = su2ChordDist u v := by
  unfold su2ChordDist qnormSq qdot
  congr 1
  simp only [Pi.sub_apply]
  change (SU2.qconj u.1 0 - SU2.qconj v.1 0) * (SU2.qconj u.1 0 - SU2.qconj v.1 0) +
    (SU2.qconj u.1 1 - SU2.qconj v.1 1) * (SU2.qconj u.1 1 - SU2.qconj v.1 1) +
    (SU2.qconj u.1 2 - SU2.qconj v.1 2) * (SU2.qconj u.1 2 - SU2.qconj v.1 2) +
    (SU2.qconj u.1 3 - SU2.qconj v.1 3) * (SU2.qconj u.1 3 - SU2.qconj v.1 3) = _
  unfold SU2.qconj; ring

private lemma su2ChordDist_mul_left_k (a u v : SU2) : su2ChordDist (a * u) (a * v) = su2ChordDist u v := by
  unfold su2ChordDist
  congr 1
  have h1 : (a * u).1 - (a * v).1 = SU2.qmul a.1 (u.1 - v.1) := by
    funext k; simp only [Pi.sub_apply]
    change SU2.qmul a.1 u.1 k - SU2.qmul a.1 v.1 k = _
    exact congrFun (qmul_sub_right_k a.1 u.1 v.1) k
  rw [h1, qnormSq_qmul, qnormSq_su2 a, one_mul]

private lemma su2ChordDist_mul_right_k (u v a : SU2) : su2ChordDist (u * a) (v * a) = su2ChordDist u v := by
  unfold su2ChordDist
  congr 1
  have h1 : (u * a).1 - (v * a).1 = SU2.qmul (u.1 - v.1) a.1 := by
    funext k; simp only [Pi.sub_apply]
    change SU2.qmul u.1 a.1 k - SU2.qmul v.1 a.1 k = _
    exact congrFun (qmul_sub_left_k u.1 v.1 a.1) k
  rw [h1, qnormSq_qmul, qnormSq_su2 a, mul_one]

/-- Helper: exact `L²` bound on `(qdot V (w u₀' x y - w u₀ x y))²` for the 3 plaquette orientations! -/
private lemma plaq3_w3_l2 {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β) {V₁ V₂ V₃ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β) (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (u₀ u₀' : SU2) :
    su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (fun k => (u₀' * x * y⁻¹).1 k - (u₀ * x * y⁻¹).1 k)) ^ 2) ≤
      qnormSq V₃ * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2 := by
  set δ := su2ChordDist u₀' u₀
  rcases (su2ChordDist_nonneg u₀' u₀).eq_or_lt with h0 | hpos
  · have heq : u₀' = u₀ := eq_of_su2ChordDist_eq_zero h0.symm
    subst heq
    have hd0 : δ = 0 := su2ChordDist_self u₀'
    rw [hd0]; simp [qdot, su2Expect2_const]
  · let a₀ : SU2 := ⟨fun k => (u₀'.1 k - u₀.1 k) / δ, by
      have hsq : δ ^ 2 = qnormSq (u₀'.1 - u₀.1) := Real.sq_sqrt (qnormSq_nonneg _)
      change ((u₀'.1 0 - u₀.1 0) / δ) ^ 2 + ((u₀'.1 1 - u₀.1 1) / δ) ^ 2 +
        ((u₀'.1 2 - u₀.1 2) / δ) ^ 2 + ((u₀'.1 3 - u₀.1 3) / δ) ^ 2 = 1
      unfold qnormSq qdot at hsq; simp only [Pi.sub_apply] at hsq
      have hne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
      rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hne]
      linarith [show (u₀'.1 0 - u₀.1 0) ^ 2 + (u₀'.1 1 - u₀.1 1) ^ 2 +
        (u₀'.1 2 - u₀.1 2) ^ 2 + (u₀'.1 3 - u₀.1 3) ^ 2 =
        (u₀'.1 0 - u₀.1 0) * (u₀'.1 0 - u₀.1 0) + (u₀'.1 1 - u₀.1 1) * (u₀'.1 1 - u₀.1 1) +
        (u₀'.1 2 - u₀.1 2) * (u₀'.1 2 - u₀.1 2) + (u₀'.1 3 - u₀.1 3) * (u₀'.1 3 - u₀.1 3) by ring]⟩
    -- Change variable `y ↦ y⁻¹` on `V₂`: `V₂' = qconj V₂`!
    let V₂' : Fin 4 → ℝ := SU2.qconj V₂
    have hV₂' : Real.sqrt (qnormSq V₂') ≤ M * β := by rwa [qnormSq_qconj]
    have hrew : su2Expect2 V₁ V₂ (fun x y => (qdot V₃ (fun k => (u₀' * x * y⁻¹).1 k - (u₀ * x * y⁻¹).1 k)) ^ 2) =
        δ ^ 2 * su2Expect2 V₁ V₂' (fun x y => (qdot V₃ (a₀ * x * y).1) ^ 2) := by
      rw [← su2Expect2_const_mul]
      unfold su2Expect2
      congr 1; funext x
      unfold su2Expect
      have hZ : su2Z V₂' = su2Z V₂ := by rw [su2Z_eq_norm_e0 V₂', su2Z_eq_norm_e0 V₂, qnormSq_qconj]
      rw [hZ]; congr 1
      rw [← MeasureTheory.integral_inv_eq_self (μ := su2Haar)
        (fun y : SU2 => (δ ^ 2 * qdot V₃ (a₀ * x * y).1 ^ 2) * Real.exp (qdot y.1 V₂'))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      have hqV : qdot y⁻¹.1 V₂' = qdot y.1 V₂ := by
        change qdot (SU2.qconj y.1) (SU2.qconj V₂) = qdot y.1 V₂; unfold qdot SU2.qconj; ring
      have hdiff : qdot V₃ (fun k => (u₀' * x * y⁻¹).1 k - (u₀ * x * y⁻¹).1 k) =
          δ * qdot V₃ (a₀ * x * y⁻¹).1 := by
        have hlin1 : (fun j => (u₀' * x).1 j - (u₀ * x).1 j) = SU2.qmul (fun j => u₀'.1 j - u₀.1 j) x.1 :=
          qmul_sub_left_k u₀'.1 u₀.1 x.1
        have hlin2 : (fun j => (u₀' * x * y⁻¹).1 j - (u₀ * x * y⁻¹).1 j) =
            SU2.qmul (SU2.qmul (fun j => u₀'.1 j - u₀.1 j) x.1) y⁻¹.1 := by
          rw [← hlin1]; exact qmul_sub_left_k (u₀' * x).1 (u₀ * x).1 y⁻¹.1
        have ha : (fun j => u₀'.1 j - u₀.1 j) = fun j => δ * a₀.1 j := funext fun j => by
          change u₀'.1 j - u₀.1 j = δ * ((u₀'.1 j - u₀.1 j) / δ); exact (mul_div_cancel₀ _ hpos.ne').symm
        have hpt : (fun j => (u₀' * x * y⁻¹).1 j - (u₀ * x * y⁻¹).1 j) =
            fun j => δ * (a₀ * x * y⁻¹).1 j := by
          rw [hlin2, ha, qmul_smul_left_k, qmul_smul_left_k]; rfl
        rw [hpt]; unfold qdot; ring
      rw [hqV, hdiff]; ring
    rw [hrew]
    have hbd := su2_expect2_qdot_mul_sq_le (V₃ := V₃) hM hβ hV₁ hV₂' a₀
    have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg δ)
    linarith

private lemma plaq3_w2_l2 {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β) {V₁ V₃ V₂ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β) (hV₃ : Real.sqrt (qnormSq V₃) ≤ M * β)
    (u₀ u₀' : SU2) :
    su2Expect2 V₁ V₃ (fun x y => (qdot V₂ (fun k => (y⁻¹ * u₀' * x).1 k - (y⁻¹ * u₀ * x).1 k)) ^ 2) ≤
      qnormSq V₂ * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2 := by
  set δ := su2ChordDist u₀' u₀
  rcases (su2ChordDist_nonneg u₀' u₀).eq_or_lt with h0 | hpos
  · have heq : u₀' = u₀ := eq_of_su2ChordDist_eq_zero h0.symm
    subst heq
    have hd0 : δ = 0 := su2ChordDist_self u₀'
    rw [hd0]; simp [qdot, su2Expect2_const]
  · let a₀ : SU2 := ⟨fun k => (u₀'.1 k - u₀.1 k) / δ, by
      have hsq : δ ^ 2 = qnormSq (u₀'.1 - u₀.1) := Real.sq_sqrt (qnormSq_nonneg _)
      change ((u₀'.1 0 - u₀.1 0) / δ) ^ 2 + ((u₀'.1 1 - u₀.1 1) / δ) ^ 2 +
        ((u₀'.1 2 - u₀.1 2) / δ) ^ 2 + ((u₀'.1 3 - u₀.1 3) / δ) ^ 2 = 1
      unfold qnormSq qdot at hsq; simp only [Pi.sub_apply] at hsq
      have hne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
      rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hne]
      linarith [show (u₀'.1 0 - u₀.1 0) ^ 2 + (u₀'.1 1 - u₀.1 1) ^ 2 +
        (u₀'.1 2 - u₀.1 2) ^ 2 + (u₀'.1 3 - u₀.1 3) ^ 2 =
        (u₀'.1 0 - u₀.1 0) * (u₀'.1 0 - u₀.1 0) + (u₀'.1 1 - u₀.1 1) * (u₀'.1 1 - u₀.1 1) +
        (u₀'.1 2 - u₀.1 2) * (u₀'.1 2 - u₀.1 2) + (u₀'.1 3 - u₀.1 3) * (u₀'.1 3 - u₀.1 3) by ring]⟩
    let V₃' : Fin 4 → ℝ := SU2.qconj V₃
    have hV₃' : Real.sqrt (qnormSq V₃') ≤ M * β := by rwa [qnormSq_qconj]
    have hrew : su2Expect2 V₁ V₃ (fun x y => (qdot V₂ (fun k => (y⁻¹ * u₀' * x).1 k - (y⁻¹ * u₀ * x).1 k)) ^ 2) =
        δ ^ 2 * su2Expect2 V₃' V₁ (fun y x => (qdot V₂ (y * a₀ * x).1) ^ 2) := by
      rw [← su2Expect2_const_mul]
      have hfub : su2Expect2 V₃' V₁ (fun y x => δ ^ 2 * (qdot V₂ (y * a₀ * x).1) ^ 2) =
          su2Expect2 V₁ V₃' (fun x y => δ ^ 2 * (qdot V₂ (y * a₀ * x).1) ^ 2) := by
        unfold su2Expect2
        refine su2Expect_fubini V₃' V₁ ?_
        have hm : Continuous (fun p : SU2 × SU2 => p.1 * a₀ * p.2) :=
          (continuous_fst.mul continuous_const).mul continuous_snd
        have hcomm : (fun p : SU2 × SU2 => δ ^ 2 * (qdot V₂ (p.1 * a₀ * p.2).1) ^ 2) =
            fun p => δ ^ 2 * (qdot (p.1 * a₀ * p.2).1 V₂) ^ 2 := by funext p; unfold qdot; ring
        rw [hcomm]; exact continuous_const.mul (((continuous_qdot_su2 V₂).comp hm).pow 2)
      rw [hfub]
      unfold su2Expect2
      congr 1; funext x
      unfold su2Expect
      have hZ : su2Z V₃' = su2Z V₃ := by rw [su2Z_eq_norm_e0 V₃', su2Z_eq_norm_e0 V₃, qnormSq_qconj]
      rw [hZ]; congr 1
      rw [← MeasureTheory.integral_inv_eq_self (μ := su2Haar)
        (fun y : SU2 => (δ ^ 2 * qdot V₂ (y * a₀ * x).1 ^ 2) * Real.exp (qdot y.1 V₃'))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      have hqV : qdot y⁻¹.1 V₃' = qdot y.1 V₃ := by
        change qdot (SU2.qconj y.1) (SU2.qconj V₃) = qdot y.1 V₃; unfold qdot SU2.qconj; ring
      have hdiff : qdot V₂ (fun k => (y⁻¹ * u₀' * x).1 k - (y⁻¹ * u₀ * x).1 k) =
          δ * qdot V₂ (y⁻¹ * a₀ * x).1 := by
        have hlin1 : (fun j => (y⁻¹ * u₀').1 j - (y⁻¹ * u₀).1 j) = SU2.qmul y⁻¹.1 (fun j => u₀'.1 j - u₀.1 j) :=
          qmul_sub_right_k y⁻¹.1 u₀'.1 u₀.1
        have hlin2 : (fun j => (y⁻¹ * u₀' * x).1 j - (y⁻¹ * u₀ * x).1 j) =
            SU2.qmul (SU2.qmul y⁻¹.1 (fun j => u₀'.1 j - u₀.1 j)) x.1 := by
          rw [← hlin1]; exact qmul_sub_left_k (y⁻¹ * u₀').1 (y⁻¹ * u₀).1 x.1
        have ha : (fun j => u₀'.1 j - u₀.1 j) = fun j => δ * a₀.1 j := funext fun j => by
          change u₀'.1 j - u₀.1 j = δ * ((u₀'.1 j - u₀.1 j) / δ); exact (mul_div_cancel₀ _ hpos.ne').symm
        have hpt : (fun j => (y⁻¹ * u₀' * x).1 j - (y⁻¹ * u₀ * x).1 j) =
            fun j => δ * (y⁻¹ * a₀ * x).1 j := by
          rw [hlin2, ha, qmul_smul_right_k, qmul_smul_left_k]; rfl
        rw [hpt]; unfold qdot; ring
      rw [hqV, hdiff]; ring
    rw [hrew]
    have hbd := su2_expect2_qdot_sandwich_sq_le (V₃ := V₂) hM hβ hV₃' hV₁ a₀
    have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg δ)
    linarith

private lemma plaq3_w1_l2 {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β) {V₂ V₃ V₁ : Fin 4 → ℝ}
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β) (hV₃ : Real.sqrt (qnormSq V₃) ≤ M * β)
    (u₀ u₀' : SU2) :
    su2Expect2 V₂ V₃ (fun x y => (qdot V₁ (fun k => (u₀'⁻¹ * y * x).1 k - (u₀⁻¹ * y * x).1 k)) ^ 2) ≤
      qnormSq V₁ * (1 / 4 + (3 / 4) * (M2UB (M * β)) ^ 2) * su2ChordDist u₀' u₀ ^ 2 := by
  have h1 := plaq3_w3_l2 hM hβ hV₃ (V₂ := SU2.qconj V₂) (by rwa [qnormSq_qconj]) (V₃ := V₁) u₀⁻¹ u₀'⁻¹
  rw [su2ChordDist_inv_k] at h1
  -- Swap `x` and `y` and invert `x` (i.e. `x ↦ x⁻¹`):
  have heq : su2Expect2 V₂ V₃ (fun x y => (qdot V₁ (fun k => (u₀'⁻¹ * y * x).1 k - (u₀⁻¹ * y * x).1 k)) ^ 2) =
      su2Expect2 V₃ (SU2.qconj V₂) (fun y x => (qdot V₁ (fun k => (u₀'⁻¹ * y * x⁻¹).1 k - (u₀⁻¹ * y * x⁻¹).1 k)) ^ 2) := by
    have hfub : su2Expect2 V₂ V₃ (fun x y => (qdot V₁ (fun k => (u₀'⁻¹ * y * x).1 k - (u₀⁻¹ * y * x).1 k)) ^ 2) =
        su2Expect2 V₃ V₂ (fun y x => (qdot V₁ (fun k => (u₀'⁻¹ * y * x).1 k - (u₀⁻¹ * y * x).1 k)) ^ 2) := by
      unfold su2Expect2
      refine su2Expect_fubini V₂ V₃ ?_
      have hq : Continuous (fun p : SU2 × SU2 => qdot V₁ (fun k => (u₀'⁻¹ * p.2 * p.1).1 k - (u₀⁻¹ * p.2 * p.1).1 k)) := by
        unfold qdot
        have hm1 : Continuous (fun p : SU2 × SU2 => u₀'⁻¹ * p.2 * p.1) := (continuous_const.mul continuous_snd).mul continuous_fst
        have hm0 : Continuous (fun p : SU2 × SU2 => u₀⁻¹ * p.2 * p.1) := (continuous_const.mul continuous_snd).mul continuous_fst
        have ht : ∀ k : Fin 4, Continuous (fun p : SU2 × SU2 => V₁ k * ((u₀'⁻¹ * p.2 * p.1).1 k - (u₀⁻¹ * p.2 * p.1).1 k)) :=
          fun k => continuous_const.mul (((continuous_su2_coord k).comp hm1).sub ((continuous_su2_coord k).comp hm0))
        exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
      exact hq.pow 2
    rw [hfub]
    unfold su2Expect2
    congr 1; funext y
    unfold su2Expect
    have hZ : su2Z (SU2.qconj V₂) = su2Z V₂ := by rw [su2Z_eq_norm_e0 (SU2.qconj V₂), su2Z_eq_norm_e0 V₂, qnormSq_qconj]
    rw [hZ]; congr 1
    rw [← MeasureTheory.integral_inv_eq_self (μ := su2Haar)
      (fun x : SU2 => qdot V₁ (fun k => (u₀'⁻¹ * y * x⁻¹).1 k - (u₀⁻¹ * y * x⁻¹).1 k) ^ 2 *
        Real.exp (qdot x.1 (SU2.qconj V₂)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hqV : qdot x⁻¹.1 (SU2.qconj V₂) = qdot x.1 V₂ := by
      change qdot (SU2.qconj x.1) (SU2.qconj V₂) = qdot x.1 V₂; unfold qdot SU2.qconj; ring
    rw [inv_inv, hqV]
  rw [heq]; exact h1

/-- **Exact 3-Choice Non-Additive `plaq3Cond` Chordal Lipschitz Theorem (`plaq3_cond_chordalLip_L2`)**:
For ANY non-additive `(v₀, v₁, v₂, v₃)`-chordal-Lipschitz `F : SU2⁴ → ℝ`,
  `|plaq3Cond β V₁ V₂ V₃ F u₀' - plaq3Cond β V₁ V₂ V₃ F u₀|`
  `≤ (v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)) * su2ChordDist u₀' u₀`! -/
theorem plaq3_cond_chordalLip_L2 {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hM : 0 ≤ M)
    (hdom : (3 - Real.sqrt 2 * (1 + β / 4)) * plaqAL2 β M ≤ β / 4)
    (hW1 : ∀ (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) →
      |su2Expect V' f - su2Expect V f| ≤ (1 / 4) * L * Real.sqrt (qnormSq (fun k => V' k - V k)))
    {V₁ V₂ V₃ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β)
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (hV₃ : Real.sqrt (qnormSq V₃) ≤ M * β)
    {F : SU2 → SU2 → SU2 → SU2 → ℝ} {v₀ v₁ v₂ v₃ : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (hF0 : ∀ u₀ u₀' u₁ u₂ u₃, |F u₀ u₁ u₂ u₃ - F u₀' u₁ u₂ u₃| ≤ v₀ * su2ChordDist u₀ u₀')
    (hF1 : ∀ u₀ u₁ u₁' u₂ u₃, |F u₀ u₁ u₂ u₃ - F u₀ u₁' u₂ u₃| ≤ v₁ * su2ChordDist u₁ u₁')
    (hF2 : ∀ u₀ u₁ u₂ u₂' u₃, |F u₀ u₁ u₂ u₃ - F u₀ u₁ u₂' u₃| ≤ v₂ * su2ChordDist u₂ u₂')
    (hF3 : ∀ u₀ u₁ u₂ u₃ u₃', |F u₀ u₁ u₂ u₃ - F u₀ u₁ u₂ u₃'| ≤ v₃ * su2ChordDist u₃ u₃')
    (u₀ u₀' : SU2) :
    |plaq3Cond β V₁ V₂ V₃ F u₀' - plaq3Cond β V₁ V₂ V₃ F u₀| ≤
      (v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)) * su2ChordDist u₀' u₀ := by
  -- First separate the direct `u₀`-variation of `F`:
  let F0 : SU2 → SU2 → SU2 → ℝ := fun u₁ u₂ u₃ => F u₀ u₁ u₂ u₃
  have hF_c3 : ∀ u : SU2, Continuous (fun p : (SU2 × SU2) × SU2 => F u p.1.1 p.1.2 p.2) := by
    intro u
    rw [Metric.continuous_iff]
    intro p ε hε
    have hd : ∀ (a : SU2), Continuous (fun b : SU2 => su2ChordDist b a) := fun a => by
      unfold su2ChordDist qnormSq qdot
      refine Real.continuous_sqrt.comp ?_
      have hc : ∀ k : Fin 4, Continuous (fun b : SU2 => (b.1 k - a.1 k) * (b.1 k - a.1 k)) :=
        fun k => ((continuous_su2_coord k).sub continuous_const).mul ((continuous_su2_coord k).sub continuous_const)
      exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
    have hcomb : Continuous (fun q : (SU2 × SU2) × SU2 =>
        v₁ * su2ChordDist q.1.1 p.1.1 + v₂ * su2ChordDist q.1.2 p.1.2 + v₃ * su2ChordDist q.2 p.2) :=
      ((continuous_const.mul ((hd p.1.1).comp (continuous_fst.comp continuous_fst))).add
        (continuous_const.mul ((hd p.1.2).comp (continuous_snd.comp continuous_fst)))).add
        (continuous_const.mul ((hd p.2).comp continuous_snd))
    have hmem : {q : (SU2 × SU2) × SU2 |
        v₁ * su2ChordDist q.1.1 p.1.1 + v₂ * su2ChordDist q.1.2 p.1.2 + v₃ * su2ChordDist q.2 p.2 < ε} ∈ nhds p :=
      (isOpen_lt hcomb continuous_const).mem_nhds (by simp [su2ChordDist_self, hε])
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem
    refine ⟨δ, hδ_pos, fun q hq => ?_⟩
    rw [Real.dist_eq]
    calc |F u q.1.1 q.1.2 q.2 - F u p.1.1 p.1.2 p.2|
        = |((F u q.1.1 q.1.2 q.2 - F u p.1.1 q.1.2 q.2) +
            (F u p.1.1 q.1.2 q.2 - F u p.1.1 p.1.2 q.2)) +
            (F u p.1.1 p.1.2 q.2 - F u p.1.1 p.1.2 p.2)| := by ring_nf
      _ ≤ |F u q.1.1 q.1.2 q.2 - F u p.1.1 q.1.2 q.2| +
          |F u p.1.1 q.1.2 q.2 - F u p.1.1 p.1.2 q.2| +
          |F u p.1.1 p.1.2 q.2 - F u p.1.1 p.1.2 p.2| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ v₁ * su2ChordDist q.1.1 p.1.1 + v₂ * su2ChordDist q.1.2 p.1.2 + v₃ * su2ChordDist q.2 p.2 :=
          add_le_add (add_le_add (hF1 u _ _ _ _) (hF2 u _ _ _ _)) (hF3 u _ _ _ _)
      _ < ε := hδ_sub hq
  -- Direct `u₀`-variation piece:
  have hdirect : |plaq3Cond β V₁ V₂ V₃ F u₀' - plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀'| ≤
      v₀ * su2ChordDist u₀' u₀ := by
    unfold plaq3Cond su2Expect3
    have htr_c : Continuous (fun p : (SU2 × SU2) × SU2 => Real.exp (β * plaqTrace4 u₀' p.1.1 p.1.2 p.2)) := by
      have hm : Continuous (fun p : (SU2 × SU2) × SU2 => u₀' * p.1.1 * p.1.2⁻¹ * p.2⁻¹) :=
        (((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
          (continuous_snd.comp continuous_fst).inv).mul continuous_snd.inv)
      exact (continuous_const.mul ((continuous_su2_coord 0).comp hm)).rexp
    set D := su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃)
    have hD_pos : 0 < D := su2Expect3_exp_plaqTrace4_pos hβ0 V₁ V₂ V₃ u₀'
    rw [← sub_div, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    -- Pointwise `|(F u₀' - F u₀) * exp| ≤ (v₀ * δ) * exp`:
    have hsub3 : ∀ (G₁ G₂ : SU2 → SU2 → SU2 → ℝ),
        Continuous (fun p : (SU2 × SU2) × SU2 => G₁ p.1.1 p.1.2 p.2) →
        Continuous (fun p : (SU2 × SU2) × SU2 => G₂ p.1.1 p.1.2 p.2) →
        (∀ u₁ u₂, Continuous (fun u₃ => G₁ u₁ u₂ u₃)) →
        (∀ u₁ u₂, Continuous (fun u₃ => G₂ u₁ u₂ u₃)) →
        (∀ u₁, Continuous (fun u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃)) →
        (∀ u₁, Continuous (fun u₂ => su2Expect V₃ fun u₃ => G₂ u₁ u₂ u₃)) →
        (su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃) -
        (su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => G₂ u₁ u₂ u₃) =
        su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃ - G₂ u₁ u₂ u₃ := by
      intro G₁ G₂ hG₁ hG₂ hG₁_3 hG₂_3 hG₁_2 hG₂_2
      have hG₁3 : Continuous (fun p : SU2 × SU2 => su2Expect V₃ fun u₃ => G₁ p.1 p.2 u₃) :=
        continuous_su2Expect_param_k V₃ (X := SU2 × SU2) (H := fun p u₃ => G₁ p.1 p.2 u₃) hG₁
      have hG₂3 : Continuous (fun p : SU2 × SU2 => su2Expect V₃ fun u₃ => G₂ p.1 p.2 u₃) :=
        continuous_su2Expect_param_k V₃ (X := SU2 × SU2) (H := fun p u₃ => G₂ p.1 p.2 u₃) hG₂
      have hG₁2 : Continuous (fun u₁ : SU2 => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃) :=
        continuous_su2Expect_param_k V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃) hG₁3
      have hG₂2 : Continuous (fun u₁ : SU2 => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => G₂ u₁ u₂ u₃) :=
        continuous_su2Expect_param_k V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ fun u₃ => G₂ u₁ u₂ u₃) hG₂3
      rw [← su2Expect_sub_k V₁ hG₁2 hG₂2]
      congr 1; funext u₁
      rw [← su2Expect_sub_k V₂ (hG₁_2 u₁) (hG₂_2 u₁)]
      congr 1; funext u₂
      rw [← su2Expect_sub_k V₃ (hG₁_3 u₁ u₂) (hG₂_3 u₁ u₂)]
    have hF_u23 : ∀ u u₁ : SU2, Continuous (fun p : SU2 × SU2 => F u u₁ p.1 p.2) := fun u u₁ =>
      (hF_c3 u).comp (((continuous_const (y := u₁)).prodMk continuous_fst).prodMk continuous_snd)
    have hF_u3 : ∀ u u₁ u₂ : SU2, Continuous (fun u₃ : SU2 => F u u₁ u₂ u₃) := fun u u₁ u₂ =>
      (hF_c3 u).comp ((continuous_const (y := (u₁, u₂))).prodMk continuous_id)
    dsimp only
    rw [hsub3 (fun u₁ u₂ u₃ => F u₀' u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
      (fun u₁ u₂ u₃ => F0 u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
      ((hF_c3 u₀').mul htr_c) ((hF_c3 u₀).mul htr_c)
      (fun u₁ u₂ => (hF_u3 u₀' u₁ u₂).mul (continuous_exp_plaqTrace4_u3 β u₀' u₁ u₂))
      (fun u₁ u₂ => (hF_u3 u₀ u₁ u₂).mul (continuous_exp_plaqTrace4_u3 β u₀' u₁ u₂))
      (fun u₁ => continuous_su2Expect_param_k V₃ (X := SU2)
        (H := fun u₂ u₃ => F u₀' u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
        ((hF_u23 u₀' u₁).mul (continuous_exp_plaqTrace4_u23 β u₀' u₁)))
      (fun u₁ => continuous_su2Expect_param_k V₃ (X := SU2)
        (H := fun u₂ u₃ => F0 u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
        ((hF_u23 u₀ u₁).mul (continuous_exp_plaqTrace4_u23 β u₀' u₁)))]
    have hrew : ∀ u₁ u₂ u₃, F u₀' u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃) -
        F0 u₁ u₂ u₃ * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃) =
        (F u₀' u₁ u₂ u₃ - F u₀ u₁ u₂ u₃) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃) := fun u₁ u₂ u₃ => by
      dsimp only [F0]; ring
    simp_rw [hrew]
    have hmono3 : ∀ (G₁ G₂ : SU2 → SU2 → SU2 → ℝ),
        Continuous (fun p : (SU2 × SU2) × SU2 => G₁ p.1.1 p.1.2 p.2) →
        Continuous (fun p : (SU2 × SU2) × SU2 => G₂ p.1.1 p.1.2 p.2) →
        (∀ u₁ u₂, Continuous (fun u₃ => G₁ u₁ u₂ u₃)) →
        (∀ u₁ u₂, Continuous (fun u₃ => G₂ u₁ u₂ u₃)) →
        (∀ u₁, Continuous (fun u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃)) →
        (∀ u₁, Continuous (fun u₂ => su2Expect V₃ fun u₃ => G₂ u₁ u₂ u₃)) →
        (∀ u₁ u₂ u₃, G₁ u₁ u₂ u₃ ≤ G₂ u₁ u₂ u₃) →
        (su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃) ≤
        (su2Expect V₁ fun u₁ => su2Expect V₂ fun u₂ => su2Expect V₃ fun u₃ => G₂ u₁ u₂ u₃) := by
      intro G₁ G₂ hG₁ hG₂ hG₁_3 hG₂_3 hG₁_2 hG₂_2 hle
      have hG₁3 : Continuous (fun p : SU2 × SU2 => su2Expect V₃ fun u₃ => G₁ p.1 p.2 u₃) :=
        continuous_su2Expect_param_k V₃ (X := SU2 × SU2) (H := fun p u₃ => G₁ p.1 p.2 u₃) hG₁
      have hG₂3 : Continuous (fun p : SU2 × SU2 => su2Expect V₃ fun u₃ => G₂ p.1 p.2 u₃) :=
        continuous_su2Expect_param_k V₃ (X := SU2 × SU2) (H := fun p u₃ => G₂ p.1 p.2 u₃) hG₂
      exact su2Expect_mono_k V₁
        (continuous_su2Expect_param_k V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ fun u₃ => G₁ u₁ u₂ u₃) hG₁3)
        (continuous_su2Expect_param_k V₂ (X := SU2) (H := fun u₁ u₂ => su2Expect V₃ fun u₃ => G₂ u₁ u₂ u₃) hG₂3)
        fun u₁ => su2Expect_mono_k V₂ (hG₁_2 u₁) (hG₂_2 u₁) fun u₂ =>
          su2Expect_mono_k V₃ (hG₁_3 u₁ u₂) (hG₂_3 u₁ u₂) fun u₃ => hle u₁ u₂ u₃
    rw [abs_le]; constructor
    · have hlo := hmono3
        (fun u₁ u₂ u₃ => -(v₀ * su2ChordDist u₀' u₀) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
        (fun u₁ u₂ u₃ => (F u₀' u₁ u₂ u₃ - F u₀ u₁ u₂ u₃) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
        (continuous_const.mul htr_c) (((hF_c3 u₀').sub (hF_c3 u₀)).mul htr_c)
        (fun u₁ u₂ => continuous_const.mul (continuous_exp_plaqTrace4_u3 β u₀' u₁ u₂))
        (fun u₁ u₂ => ((hF_u3 u₀' u₁ u₂).sub (hF_u3 u₀ u₁ u₂)).mul (continuous_exp_plaqTrace4_u3 β u₀' u₁ u₂))
        (fun u₁ => continuous_su2Expect_param_k V₃ (X := SU2)
          (H := fun u₂ u₃ => -(v₀ * su2ChordDist u₀' u₀) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
          (continuous_const.mul (continuous_exp_plaqTrace4_u23 β u₀' u₁)))
        (fun u₁ => continuous_su2Expect_param_k V₃ (X := SU2)
          (H := fun u₂ u₃ => (F u₀' u₁ u₂ u₃ - F u₀ u₁ u₂ u₃) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
          (((hF_u23 u₀' u₁).sub (hF_u23 u₀ u₁)).mul (continuous_exp_plaqTrace4_u23 β u₀' u₁)))
        fun u₁ u₂ u₃ => mul_le_mul_of_nonneg_right (abs_le.mp (hF0 u₀' u₀ u₁ u₂ u₃)).1 (Real.exp_pos _).le
      simp_rw [su2Expect_const_mul_k] at hlo; linarith
    · have hhi := hmono3
        (fun u₁ u₂ u₃ => (F u₀' u₁ u₂ u₃ - F u₀ u₁ u₂ u₃) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
        (fun u₁ u₂ u₃ => (v₀ * su2ChordDist u₀' u₀) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
        (((hF_c3 u₀').sub (hF_c3 u₀)).mul htr_c) (continuous_const.mul htr_c)
        (fun u₁ u₂ => ((hF_u3 u₀' u₁ u₂).sub (hF_u3 u₀ u₁ u₂)).mul (continuous_exp_plaqTrace4_u3 β u₀' u₁ u₂))
        (fun u₁ u₂ => continuous_const.mul (continuous_exp_plaqTrace4_u3 β u₀' u₁ u₂))
        (fun u₁ => continuous_su2Expect_param_k V₃ (X := SU2)
          (H := fun u₂ u₃ => (F u₀' u₁ u₂ u₃ - F u₀ u₁ u₂ u₃) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
          (((hF_u23 u₀' u₁).sub (hF_u23 u₀ u₁)).mul (continuous_exp_plaqTrace4_u23 β u₀' u₁)))
        (fun u₁ => continuous_su2Expect_param_k V₃ (X := SU2)
          (H := fun u₂ u₃ => (v₀ * su2ChordDist u₀' u₀) * Real.exp (β * plaqTrace4 u₀' u₁ u₂ u₃))
          (continuous_const.mul (continuous_exp_plaqTrace4_u23 β u₀' u₁)))
        fun u₁ u₂ u₃ => mul_le_mul_of_nonneg_right (abs_le.mp (hF0 u₀' u₀ u₁ u₂ u₃)).2 (Real.exp_pos _).le
      simp_rw [su2Expect_const_mul_k] at hhi; linarith
  -- Indirect variation piece: take the MINIMUM of the 3 inner-link marginalizations `k ∈ {1, 2, 3}`!
  have hB3 : |plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀' - plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀| ≤
      ((β / 4) * v₃ + plaqAL2 β M * Real.sqrt ((v₁ + (β / 4) * v₃) ^ 2 + (v₂ + (β / 4) * v₃) ^ 2)) *
        su2ChordDist u₀' u₀ := by
    rw [plaq3Cond_eq_inner3, plaq3Cond_eq_inner3]
    refine innerPlaqCond3_chordalLip hβ0 hM hW1 hV₁ hV₂ hV₃ ?_ ?_ ?_ ?_
      (plaq3_w3_l2 hM hβ0 hV₁ hV₂) hv₁ hv₂ hv₃ (hF1 u₀) (hF2 u₀) (hF3 u₀) u₀ u₀'
    · exact ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).mul continuous_snd.inv
    · intro a b x y; rw [su2ChordDist_mul_right_k, su2ChordDist_mul_right_k]
    · intro a x x' y; rw [su2ChordDist_mul_right_k, su2ChordDist_mul_left_k]
    · intro a x y y'; rw [su2ChordDist_mul_left_k, su2ChordDist_inv_k]
  have hB2 : |plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀' - plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀| ≤
      ((β / 4) * v₂ + plaqAL2 β M * Real.sqrt ((v₁ + (β / 4) * v₂) ^ 2 + (v₃ + (β / 4) * v₂) ^ 2)) *
        su2ChordDist u₀' u₀ := by
    rw [plaq3Cond_eq_inner2 β V₁ V₂ V₃ (hF_c3 u₀), plaq3Cond_eq_inner2 β V₁ V₂ V₃ (hF_c3 u₀)]
    refine innerPlaqCond3_chordalLip hβ0 hM hW1 hV₁ hV₃ hV₂ ?_ ?_ ?_ ?_
      (plaq3_w2_l2 hM hβ0 hV₁ hV₃) hv₁ hv₃ hv₂
      (fun x x' y z => hF1 u₀ x x' z y) (fun x y y' z => hF3 u₀ x z y y') (fun x y z z' => hF2 u₀ x z z' y) u₀ u₀'
    · exact (continuous_snd.inv.mul (continuous_fst.comp continuous_fst)).mul (continuous_snd.comp continuous_fst)
    · intro a b x y; rw [su2ChordDist_mul_right_k, su2ChordDist_mul_left_k]
    · intro a x x' y; rw [su2ChordDist_mul_left_k]
    · intro a x y y'; rw [su2ChordDist_mul_right_k, su2ChordDist_mul_right_k, su2ChordDist_inv_k]
  have hB1 : |plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀' - plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀| ≤
      ((β / 4) * v₁ + plaqAL2 β M * Real.sqrt ((v₂ + (β / 4) * v₁) ^ 2 + (v₃ + (β / 4) * v₁) ^ 2)) *
        su2ChordDist u₀' u₀ := by
    rw [plaq3Cond_eq_inner1 β V₁ V₂ V₃ (hF_c3 u₀), plaq3Cond_eq_inner1 β V₁ V₂ V₃ (hF_c3 u₀)]
    refine innerPlaqCond3_chordalLip hβ0 hM hW1 hV₂ hV₃ hV₁ ?_ ?_ ?_ ?_
      (plaq3_w1_l2 hM hβ0 hV₂ hV₃) hv₂ hv₃ hv₁
      (fun x x' y z => hF2 u₀ z x x' y) (fun x y y' z => hF3 u₀ z x y y') (fun x y z z' => hF1 u₀ z z' x y) u₀ u₀'
    · exact ((continuous_fst.comp continuous_fst).inv.mul continuous_snd).mul (continuous_snd.comp continuous_fst)
    · intro a b x y; rw [su2ChordDist_mul_right_k, su2ChordDist_mul_right_k, su2ChordDist_inv_k]
    · intro a x x' y; rw [su2ChordDist_mul_left_k]
    · intro a x y y'; rw [su2ChordDist_mul_right_k, su2ChordDist_mul_left_k]
  -- Pick whichever of `v₁, v₂, v₃` is smallest and apply `three_way_min_chord_bound`!
  have hA0 : 0 ≤ plaqAL2 β M := by unfold plaqAL2; positivity
  have hind : |plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀' - plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀| ≤
      plaqIndL2 β M * (v₁ + v₂ + v₃) * su2ChordDist u₀' u₀ := by
    have hd_nn := su2ChordDist_nonneg u₀' u₀
    unfold plaqIndL2
    by_cases h32 : v₃ ≤ v₂
    · by_cases h31 : v₃ ≤ v₁
      · -- `v₃` is smallest: use `hB3`!
        rcases le_total v₂ v₁ with h21 | h12
        · exact hB3.trans (mul_le_mul_of_nonneg_right
            (three_way_min_chord_bound hv₃ h32 h21 hβ0 hβ1 hA0 hdom) hd_nn)
        · have h := three_way_min_chord_bound hv₃ h31 h12 hβ0 hβ1 hA0 hdom
          rw [add_comm ((v₂ + (β / 4) * v₃) ^ 2), show v₂ + v₁ + v₃ = v₁ + v₂ + v₃ by ring] at h
          exact hB3.trans (mul_le_mul_of_nonneg_right h hd_nn)
      · -- `v₁ < v₃ ≤ v₂`: `v₁` is smallest, use `hB1`!
        have h := three_way_min_chord_bound hv₁ (le_of_not_ge h31) h32 hβ0 hβ1 hA0 hdom
        rw [show v₂ + v₃ + v₁ = v₁ + v₂ + v₃ by ring] at h
        exact hB1.trans (mul_le_mul_of_nonneg_right h hd_nn)
    · by_cases h21 : v₂ ≤ v₁
      · -- `v₂` is smallest (`v₂ < v₃` and `v₂ ≤ v₁`): use `hB2`!
        rcases le_total v₃ v₁ with h31 | h13
        · have h := three_way_min_chord_bound hv₂ (le_of_not_ge h32) h31 hβ0 hβ1 hA0 hdom
          rw [show v₁ + v₃ + v₂ = v₁ + v₂ + v₃ by ring] at h
          exact hB2.trans (mul_le_mul_of_nonneg_right h hd_nn)
        · have h := three_way_min_chord_bound hv₂ h21 h13 hβ0 hβ1 hA0 hdom
          rw [add_comm ((v₃ + (β / 4) * v₂) ^ 2), show v₃ + v₁ + v₂ = v₁ + v₂ + v₃ by ring] at h
          exact hB2.trans (mul_le_mul_of_nonneg_right h hd_nn)
      · -- `v₁ < v₂ < v₃`: `v₁` is smallest, use `hB1`!
        have h := three_way_min_chord_bound hv₁ (le_of_not_ge h21) (le_of_not_ge h32) hβ0 hβ1 hA0 hdom
        rw [add_comm ((v₃ + (β / 4) * v₁) ^ 2), show v₃ + v₂ + v₁ = v₁ + v₂ + v₃ by ring] at h
        exact hB1.trans (mul_le_mul_of_nonneg_right h hd_nn)
  have _ := hv₀
  calc |plaq3Cond β V₁ V₂ V₃ F u₀' - plaq3Cond β V₁ V₂ V₃ F u₀|
      = |(plaq3Cond β V₁ V₂ V₃ F u₀' - plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀') +
         (plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀' - plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀)| := by
        have heq0 : plaq3Cond β V₁ V₂ V₃ (fun _ => F0) u₀ = plaq3Cond β V₁ V₂ V₃ F u₀ := rfl
        rw [heq0]; ring_nf
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ v₀ * su2ChordDist u₀' u₀ + plaqIndL2 β M * (v₁ + v₂ + v₃) * su2ChordDist u₀' u₀ :=
        add_le_add hdirect hind
    _ = (v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)) * su2ChordDist u₀' u₀ := by ring

/-- Helper: single-link vMF covariance `|probCov (su2VmfMeasure V) f (fun u => qdot u.1 W)| ≤ (1 / 4) * L * ‖W‖`
derived directly from any `W₁ ≤ 1/4` bound `hW1` by differentiating `s ↦ su2Expect (V + s W) f` at `s = 0`! -/
theorem su2_vmf_cov_le_quarter_of_w1
    (hW1 : ∀ (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) →
      |su2Expect V' f - su2Expect V f| ≤ (1 / 4) * L * Real.sqrt (qnormSq (fun k => V' k - V k)))
    (V W : Fin 4 → ℝ) {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    |probCov (su2VmfMeasure V) f (fun u => qdot u.1 W)| ≤ (1 / 4) * L * Real.sqrt (qnormSq W) := by
  have hf_c : Continuous f := continuous_of_chordalLip_k hL hlip
  let φ : ℝ → ℝ := fun s => su2Expect (fun k => V k + s * W k) f
  -- Exact derivative `HasDerivAt φ (probCov (su2VmfMeasure V) f (qdot · W)) 0`:
  have hderiv : HasDerivAt φ (probCov (su2VmfMeasure V) f (fun u => qdot u.1 W)) 0 := by
    let N : ℝ → ℝ := fun s => ∫ u : SU2, f u * Real.exp (qdot u.1 (fun k => V k + s * W k)) ∂su2Haar
    let D : ℝ → ℝ := fun s => ∫ u : SU2, Real.exp (qdot u.1 (fun k => V k + s * W k)) ∂su2Haar
    have hsub_deriv : ∀ (g : SU2 → ℝ), Continuous g →
        HasDerivAt (fun s => ∫ u : SU2, g u * Real.exp (qdot u.1 (fun k => V k + s * W k)) ∂su2Haar)
          (∫ u : SU2, g u * qdot u.1 W * Real.exp (qdot u.1 V) ∂su2Haar) 0 := by
      intro g hg
      have hbd_c : Continuous (fun u : SU2 => |g u * qdot u.1 W| * Real.exp (qdot u.1 V + |qdot u.1 W|)) :=
        ((hg.mul (continuous_qdot_su2 W)).abs).mul ((continuous_qdot_su2 V).add (continuous_qdot_su2 W).abs).rexp
      obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SU2)) hbd_c.continuousOn
      let K : ℝ := |g u0 * qdot u0.1 W| * Real.exp (qdot u0.1 V + |qdot u0.1 W|)
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := su2Haar) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        (F := fun s u => g u * Real.exp (qdot u.1 (fun k => V k + s * W k)))
        (F' := fun s u => g u * qdot u.1 W * Real.exp (qdot u.1 (fun k => V k + s * W k)))
        (bound := fun _ => K)
        (Filter.Eventually.of_forall fun s =>
          (hg.mul (continuous_qdot_su2 _).rexp).aestronglyMeasurable)
        ((hg.mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((hg.mul (continuous_qdot_su2 W)).mul (continuous_qdot_su2 _).rexp).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          have hq : qdot u.1 (fun k => V k + s * W k) = qdot u.1 V + s * qdot u.1 W := by unfold qdot; ring
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hq]
          have hle1 : s * qdot u.1 W ≤ |qdot u.1 W| := by
            calc s * qdot u.1 W ≤ |s * qdot u.1 W| := le_abs_self _
              _ = |s| * |qdot u.1 W| := abs_mul s _
              _ ≤ 1 * |qdot u.1 W| := mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
              _ = |qdot u.1 W| := one_mul _
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)).trans
            (hu0 (Set.mem_univ u)))
        (integrable_const (μ := su2Haar) K)
        (Filter.Eventually.of_forall fun u s _ => by
          have hfn : (fun x => g u * Real.exp (qdot u.1 (fun k => V k + x * W k))) =
              fun x => g u * Real.exp (qdot u.1 V + x * qdot u.1 W) := by
            funext x; congr 2; unfold qdot; ring
          rw [hfn]
          have hd1 : HasDerivAt (fun τ => qdot u.1 V + τ * qdot u.1 W) (qdot u.1 W) s := by
            simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (qdot u.1 W)).const_add (qdot u.1 V)
          have hd2 := hd1.exp.const_mul (g u)
          have hval : g u * (Real.exp (qdot u.1 V + s * qdot u.1 W) * qdot u.1 W) =
              g u * qdot u.1 W * Real.exp (qdot u.1 (fun k => V k + s * W k)) := by
            have hqs : qdot u.1 (fun k => V k + s * W k) = qdot u.1 V + s * qdot u.1 W := by unfold qdot; ring
            rw [hqs]; ring
          rwa [hval] at hd2)
      simpa only [zero_mul, add_zero] using h.2
    have hNd := hsub_deriv f hf_c
    have hDd : HasDerivAt D (∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 V) ∂su2Haar) 0 := by
      simpa only [one_mul] using hsub_deriv (fun _ => (1 : ℝ)) continuous_const
    have hD0 : D 0 = su2Z V := by dsimp only [D]; simp [su2Z]
    have hN0 : N 0 = ∫ u : SU2, f u * Real.exp (qdot u.1 V) ∂su2Haar := by dsimp only [N]; simp
    have hdiv := hNd.div hDd (by rw [hD0]; exact (su2Z_pos_k V).ne')
    have hcov_eq : ((∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 V) ∂su2Haar) * D 0 -
        N 0 * ∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 V) ∂su2Haar) / (D 0) ^ 2 =
        probCov (su2VmfMeasure V) f (fun u => qdot u.1 W) := by
      unfold probCov probMean
      rw [integral_su2VmfMeasure, integral_su2VmfMeasure, integral_su2VmfMeasure]
      unfold su2Expect
      rw [hD0, hN0]
      have hsub_id : su2Expect V (fun u => (f u - su2Expect V f) * (qdot u.1 W - su2Expect V (fun u => qdot u.1 W))) =
          su2Expect V (fun u => f u * qdot u.1 W) - su2Expect V f * su2Expect V (fun u => qdot u.1 W) := by
        have hrew : (fun u : SU2 => (f u - su2Expect V f) * (qdot u.1 W - su2Expect V (fun u => qdot u.1 W))) =
            fun u => (f u * qdot u.1 W + (-su2Expect V (fun u => qdot u.1 W)) * f u) +
              ((-su2Expect V f) * qdot u.1 W + su2Expect V f * su2Expect V (fun u => qdot u.1 W)) := by
          funext u; ring
        have hc1 : Continuous (fun u : SU2 => f u * qdot u.1 W) := hf_c.mul (continuous_qdot_su2 W)
        have hc2 : Continuous (fun u : SU2 => (-su2Expect V (fun u => qdot u.1 W)) * f u) := continuous_const.mul hf_c
        have hc3 : Continuous (fun u : SU2 => (-su2Expect V f) * qdot u.1 W) := continuous_const.mul (continuous_qdot_su2 W)
        have hc4 : Continuous (fun _ : SU2 => su2Expect V f * su2Expect V (fun u => qdot u.1 W)) := continuous_const
        rw [hrew,
          su2Expect_add_k V (f := fun u => f u * qdot u.1 W + (-su2Expect V (fun u => qdot u.1 W)) * f u)
            (g := fun u => (-su2Expect V f) * qdot u.1 W + su2Expect V f * su2Expect V (fun u => qdot u.1 W))
            (hc1.add hc2) (hc3.add hc4),
          su2Expect_add_k V (f := fun u => f u * qdot u.1 W) (g := fun u => (-su2Expect V (fun u => qdot u.1 W)) * f u) hc1 hc2,
          su2Expect_add_k V (f := fun u => (-su2Expect V f) * qdot u.1 W) (g := fun _ => su2Expect V f * su2Expect V (fun u => qdot u.1 W)) hc3 hc4,
          su2Expect_const_mul_k, su2Expect_const_mul_k, su2Expect_const_k]
        ring
      have heq_l : (∫ u : SU2, (f u - (∫ x : SU2, f x * Real.exp (qdot x.1 V) ∂su2Haar) / su2Z V) *
          (qdot u.1 W - (∫ x : SU2, qdot x.1 W * Real.exp (qdot x.1 V) ∂su2Haar) / su2Z V) *
          Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V =
          su2Expect V (fun u => (f u - su2Expect V f) * (qdot u.1 W - su2Expect V (fun u => qdot u.1 W))) := rfl
      rw [heq_l, hsub_id]; unfold su2Expect; field_simp [(su2Z_pos_k V).ne']
    rw [hcov_eq] at hdiv
    exact hdiv
  -- Pass to the limit `s → 0⁺` in `|φ s - φ 0| / s ≤ (1/4) L √(qnormSq W)`:
  have hlim : Tendsto (fun s : ℝ => |(φ s - φ 0) / s|) (nhdsWithin 0 (Ioi 0))
      (nhds |probCov (su2VmfMeasure V) f (fun u => qdot u.1 W)|) := by
    have ht := hderiv.tendsto_slope_zero_right
    have heq : (fun s : ℝ => |(φ s - φ 0) / s|) = fun s => |s⁻¹ • (φ s - φ 0)| := by
      funext s; rw [smul_eq_mul, inv_mul_eq_div]
    rw [heq]
    simpa only [zero_add] using ht.abs
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h1 := hW1 (fun k => V k + (0 : ℝ) * W k) (fun k => V k + s * W k) hL hlip
  have hq : Real.sqrt (qnormSq (fun k => (V k + s * W k) - (V k + 0 * W k))) = s * Real.sqrt (qnormSq W) := by
    have hq2 : qnormSq (fun k => (V k + s * W k) - (V k + 0 * W k)) = s ^ 2 * qnormSq W := by
      unfold qnormSq qdot; ring
    rw [hq2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  rw [hq] at h1
  dsimp only [φ]; linarith

/-- **MAIN LITERAL 4-LINK PLAQUETTE NON-ADDITIVE SENSITIVITY THEOREM (`plaq4_nonadditive_sensitivity_le`)**:
For EVERY `0 ≤ β ≤ 31 / 100`, `M = 5` (or any `M ≥ 0` with `plaqS1 β M ≤ 1/2`, `plaqDelta β M < 1`,
and `(3 - √2 (1 + β / 4)) * plaqAL2 β M ≤ β / 4`), EVERY external staples `V₀, V₀', V₁, V₂, V₃`
with `‖V₁‖, ‖V₂‖, ‖V₃‖ ≤ M β`, and EVERY arbitrary non-additive `(v₀, v₁, v₂, v₃)`-chordal-Lipschitz
observable `F : SU2⁴ → ℝ`:
  `|plaq4Expect β V₀' V₁ V₂ V₃ F - plaq4Expect β V₀ V₁ V₂ V₃ F|`
  `≤ plaqW1Coeff β M * (v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)) * √(qnormSq (V₀' - V₀))`! -/
theorem plaq4_nonadditive_sensitivity_le {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hM : 0 ≤ M)
    (hs1_half : plaqS1 β M ≤ 1 / 2) (hdelta_lt : plaqDelta β M < 1)
    (hdom : (3 - Real.sqrt 2 * (1 + β / 4)) * plaqAL2 β M ≤ β / 4)
    (hW1 : ∀ (V V' : Fin 4 → ℝ) {f : SU2 → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) →
      |su2Expect V' f - su2Expect V f| ≤ (1 / 4) * L * Real.sqrt (qnormSq (fun k => V' k - V k)))
    (V₀ V₀' : Fin 4 → ℝ) {V₁ V₂ V₃ : Fin 4 → ℝ}
    (hV₁ : Real.sqrt (qnormSq V₁) ≤ M * β)
    (hV₂ : Real.sqrt (qnormSq V₂) ≤ M * β)
    (hV₃ : Real.sqrt (qnormSq V₃) ≤ M * β)
    {F : SU2 → SU2 → SU2 → SU2 → ℝ} {v₀ v₁ v₂ v₃ : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (hF0 : ∀ u₀ u₀' u₁ u₂ u₃, |F u₀ u₁ u₂ u₃ - F u₀' u₁ u₂ u₃| ≤ v₀ * su2ChordDist u₀ u₀')
    (hF1 : ∀ u₀ u₁ u₁' u₂ u₃, |F u₀ u₁ u₂ u₃ - F u₀ u₁' u₂ u₃| ≤ v₁ * su2ChordDist u₁ u₁')
    (hF2 : ∀ u₀ u₁ u₂ u₂' u₃, |F u₀ u₁ u₂ u₃ - F u₀ u₁ u₂' u₃| ≤ v₂ * su2ChordDist u₂ u₂')
    (hF3 : ∀ u₀ u₁ u₂ u₃ u₃', |F u₀ u₁ u₂ u₃ - F u₀ u₁ u₂ u₃'| ≤ v₃ * su2ChordDist u₃ u₃') :
    |plaq4Expect β V₀' V₁ V₂ V₃ F - plaq4Expect β V₀ V₁ V₂ V₃ F| ≤
      plaqW1Coeff β M * (v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)) *
        Real.sqrt (qnormSq (fun k => V₀' k - V₀ k)) := by
  let g : SU2 → ℝ := plaq3Cond β V₁ V₂ V₃ F
  let Lg : ℝ := v₀ + plaqIndL2 β M * (v₁ + v₂ + v₃)
  have hLg_nn : 0 ≤ Lg := by
    dsimp only [Lg]; unfold plaqIndL2 plaqAL2; positivity
  have hg_lip : ∀ u₀ u₀' : SU2, |g u₀' - g u₀| ≤ Lg * su2ChordDist u₀' u₀ := fun u₀ u₀' =>
    plaq3_cond_chordalLip_L2 hβ0 hβ1 hM hdom hW1 hV₁ hV₂ hV₃ hv₀ hv₁ hv₂ hv₃ hF0 hF1 hF2 hF3 u₀ u₀'
  have hg_c : Continuous g := continuous_of_chordalLip_k hLg_nn fun u v => hg_lip v u
  let Ψ : SU2 → ℝ := fun u₀ => su2Expect3 V₁ V₂ V₃ (fun u₁ u₂ u₃ => Real.exp (β * plaqTrace4 u₀ u₁ u₂ u₃))
  have hΨ_pos : ∀ u₀ : SU2, 0 < Ψ u₀ := fun u₀ => su2Expect3_exp_plaqTrace4_pos hβ0 V₁ V₂ V₃ u₀
  have hΨ_c : Continuous Ψ := by
    have h4 : Continuous (fun p : ((SU2 × SU2) × SU2) × SU2 =>
        Real.exp (β * plaqTrace4 p.1.1.1 p.1.1.2 p.1.2 p.2)) := by
      have hm : Continuous (fun p : ((SU2 × SU2) × SU2) × SU2 =>
          p.1.1.1 * p.1.1.2 * p.1.2⁻¹ * p.2⁻¹) :=
        ((((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul
          (continuous_snd.comp continuous_fst).inv).mul continuous_snd.inv)
      exact (continuous_const.mul ((continuous_su2_coord 0).comp hm)).rexp
    exact continuous_su2Expect_param_k V₁ (X := SU2)
      (continuous_su2Expect_param_k V₂ (X := SU2 × SU2)
        (continuous_su2Expect_param_k V₃ (X := (SU2 × SU2) × SU2) h4))
  -- Rewrite `plaq4Expect β V V₁ V₂ V₃ F` in terms of `g` and `Ψ`:
  have hrew4 : ∀ V : Fin 4 → ℝ, plaq4Expect β V V₁ V₂ V₃ F =
      (∫ u₀ : SU2, g u₀ * Ψ u₀ * Real.exp (qdot u₀.1 V) ∂su2Haar) /
        (∫ u₀ : SU2, Ψ u₀ * Real.exp (qdot u₀.1 V) ∂su2Haar) := fun V => by
    unfold plaq4Expect
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
    dsimp only [g, plaq3Cond, Ψ]
    rw [div_mul_cancel₀ _ (hΨ_pos u₀).ne']
  -- Interpolate `V(t) = V₀ + t (V₀' - V₀)` on `[0, 1]`:
  let ΔV : Fin 4 → ℝ := fun k => V₀' k - V₀ k
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V₀ k + t * ΔV k
  let N : ℝ → ℝ := fun t => ∫ u₀ : SU2, g u₀ * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar
  let D : ℝ → ℝ := fun t => ∫ u₀ : SU2, Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar
  let Q : ℝ → ℝ := fun t => N t / D t
  have hQ0 : Q 0 = plaq4Expect β V₀ V₁ V₂ V₃ F := by
    rw [hrew4]; dsimp only [Q, N, D, Vt]; simp
  have hQ1 : Q 1 = plaq4Expect β V₀' V₁ V₂ V₃ F := by
    rw [hrew4]; dsimp only [Q, N, D, Vt, ΔV]; simp
  have hD_pos : ∀ t : ℝ, 0 < D t := fun t => by
    have hcont : Continuous (fun u₀ : SU2 => Ψ u₀ * Real.exp (qdot u₀.1 (Vt t))) :=
      hΨ_c.mul (continuous_qdot_su2 _).rexp
    obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SU2)) hcont.continuousOn
    have hle := integral_mono (integrable_const (μ := su2Haar) _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun u₀ => hu_min (Set.mem_univ u₀)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (mul_pos (hΨ_pos u_min) (Real.exp_pos _)) hle
  -- Differentiate `N` and `D` at every `t ∈ [0, 1]` and bound `|Q' t| ≤ plaqW1Coeff β M * Lg * ‖ΔV‖`!
  let Cbd : ℝ := plaqW1Coeff β M * Lg * Real.sqrt (qnormSq ΔV)
  have hQ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt Q (((∫ u₀ : SU2, g u₀ * qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) * D t -
        N t * (∫ u₀ : SU2, qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar)) / (D t) ^ 2) t ∧
      |((∫ u₀ : SU2, g u₀ * qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) * D t -
        N t * (∫ u₀ : SU2, qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar)) / (D t) ^ 2| ≤ Cbd := by
    intro t _
    have hsub_d : ∀ (φ : SU2 → ℝ), Continuous φ →
        HasDerivAt (fun s => ∫ u₀ : SU2, φ u₀ * Real.exp (qdot u₀.1 (Vt s)) ∂su2Haar)
          (∫ u₀ : SU2, φ u₀ * qdot u₀.1 ΔV * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) t := by
      intro φ hφ
      have hbd_c : Continuous (fun u₀ : SU2 =>
          |φ u₀ * qdot u₀.1 ΔV| * Real.exp (qdot u₀.1 V₀ + (|t| + 1) * |qdot u₀.1 ΔV|)) :=
        ((hφ.mul (continuous_qdot_su2 ΔV)).abs).mul
          ((continuous_qdot_su2 V₀).add (continuous_const.mul (continuous_qdot_su2 ΔV).abs)).rexp
      obtain ⟨u_m, _, hu_m⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SU2)) hbd_c.continuousOn
      let K : ℝ := |φ u_m * qdot u_m.1 ΔV| * Real.exp (qdot u_m.1 V₀ + (|t| + 1) * |qdot u_m.1 ΔV|)
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := su2Haar) (Metric.ball_mem_nhds t zero_lt_one)
        (F := fun s u₀ => φ u₀ * Real.exp (qdot u₀.1 (Vt s)))
        (F' := fun s u₀ => φ u₀ * qdot u₀.1 ΔV * Real.exp (qdot u₀.1 (Vt s)))
        (bound := fun _ => K)
        (Filter.Eventually.of_forall fun s => (hφ.mul (continuous_qdot_su2 _).rexp).aestronglyMeasurable)
        ((hφ.mul (continuous_qdot_su2 _).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((hφ.mul (continuous_qdot_su2 ΔV)).mul (continuous_qdot_su2 _).rexp).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u₀ s hs => by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hsa : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t, hs]
          have hq : qdot u₀.1 (Vt s) = qdot u₀.1 V₀ + s * qdot u₀.1 ΔV := by unfold Vt qdot; ring
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hq]
          have hle1 : s * qdot u₀.1 ΔV ≤ (|t| + 1) * |qdot u₀.1 ΔV| := by
            calc s * qdot u₀.1 ΔV ≤ |s * qdot u₀.1 ΔV| := le_abs_self _
              _ = |s| * |qdot u₀.1 ΔV| := abs_mul s _
              _ ≤ (|t| + 1) * |qdot u₀.1 ΔV| := mul_le_mul_of_nonneg_right hsa (abs_nonneg _)
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)).trans
            (hu_m (Set.mem_univ u₀)))
        (integrable_const (μ := su2Haar) K)
        (Filter.Eventually.of_forall fun u₀ s _ => by
          have hfn : (fun x => φ u₀ * Real.exp (qdot u₀.1 (Vt x))) =
              fun x => φ u₀ * Real.exp (qdot u₀.1 V₀ + x * qdot u₀.1 ΔV) := by
            funext x; congr 2; unfold Vt qdot; ring
          rw [hfn]
          have hd1 : HasDerivAt (fun τ => qdot u₀.1 V₀ + τ * qdot u₀.1 ΔV) (qdot u₀.1 ΔV) s := by
            simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (qdot u₀.1 ΔV)).const_add (qdot u₀.1 V₀)
          have hd2 := hd1.exp.const_mul (φ u₀)
          have hval : φ u₀ * (Real.exp (qdot u₀.1 V₀ + s * qdot u₀.1 ΔV) * qdot u₀.1 ΔV) =
              φ u₀ * qdot u₀.1 ΔV * Real.exp (qdot u₀.1 (Vt s)) := by
            have hqs : qdot u₀.1 (Vt s) = qdot u₀.1 V₀ + s * qdot u₀.1 ΔV := by unfold Vt qdot; ring
            rw [hqs]; ring
          rwa [hval] at hd2)
      exact h.2
    have hNd : HasDerivAt N (∫ u₀ : SU2, g u₀ * qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) t := by
      have h1 := hsub_d (fun u₀ => g u₀ * Ψ u₀) (hg_c.mul hΨ_c)
      convert h1 using 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => by ring)
    have hDd : HasDerivAt D (∫ u₀ : SU2, qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) t := by
      have h1 := hsub_d Ψ hΨ_c
      convert h1 using 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => by ring)
    refine ⟨hNd.div hDd (hD_pos t).ne', ?_⟩
    -- Apply `literal_plaq_marginal_ratio_le` + `perturbed_vmf_cov_stability` at `V₀ = Vt t`!
    obtain ⟨_, _, hr_pos, hr_one, hr_bd, hr_cont, hmarg_eq⟩ :=
      literal_plaq_marginal_ratio_le hβ0 hM (V₀ := Vt t) hV₁ hV₂ hV₃ hs1_half hdelta_lt
    set h_lin : Fin 4 → ℝ :=
      fun k => (c1 β / c0 β) *
        (SU2.qmul (SU2.qmul (su2MeanVec V₃) (su2MeanVec V₂)) (SU2.qconj (su2MeanVec V₁))) k
    set Veff : Fin 4 → ℝ := fun k => Vt t k + h_lin k
    set W : SU2 → ℝ := fun u₀ => Ψ u₀ / (c0 β * Real.exp (qdot u₀.1 h_lin))
    set Z_W : ℝ := ∫ u₀, W u₀ ∂(su2VmfMeasure Veff)
    set r : SU2 → ℝ := fun u₀ => W u₀ / Z_W
    -- Identify the quotient derivative with `pertCov (su2VmfMeasure Veff) r g (qdot · ΔV)`:
    have hEq_cov : ((∫ u₀ : SU2, g u₀ * qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) * D t -
        N t * (∫ u₀ : SU2, qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar)) / (D t) ^ 2 =
        pertCov (su2VmfMeasure Veff) r g (fun u₀ => qdot u₀.1 ΔV) := by
      have h1 := hmarg_eq (fun u₀ => g u₀ * qdot u₀.1 ΔV) (hg_c.mul (continuous_qdot_su2 ΔV))
      have h2 := hmarg_eq g hg_c
      have h3 := hmarg_eq (fun u₀ => qdot u₀.1 ΔV) (continuous_qdot_su2 ΔV)
      have hpert_expand : pertCov (su2VmfMeasure Veff) r g (fun u₀ => qdot u₀.1 ΔV) =
          (∫ u₀, r u₀ * (g u₀ * qdot u₀.1 ΔV) ∂(su2VmfMeasure Veff)) -
          (∫ u₀, r u₀ * g u₀ ∂(su2VmfMeasure Veff)) *
            (∫ u₀, r u₀ * qdot u₀.1 ΔV ∂(su2VmfMeasure Veff)) := by
        unfold pertCov pertMean
        have hi_rg : Integrable (fun u₀ => r u₀ * g u₀) (su2VmfMeasure Veff) :=
          (hr_cont.mul hg_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi_rq : Integrable (fun u₀ => r u₀ * qdot u₀.1 ΔV) (su2VmfMeasure Veff) :=
          (hr_cont.mul (continuous_qdot_su2 ΔV)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi_rgq : Integrable (fun u₀ => r u₀ * (g u₀ * qdot u₀.1 ΔV)) (su2VmfMeasure Veff) :=
          (hr_cont.mul (hg_c.mul (continuous_qdot_su2 ΔV))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi_r : Integrable r (su2VmfMeasure Veff) :=
          hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        set mg := ∫ u₀, r u₀ * g u₀ ∂(su2VmfMeasure Veff)
        set mq := ∫ u₀, r u₀ * qdot u₀.1 ΔV ∂(su2VmfMeasure Veff)
        have hrew : (fun u₀ : SU2 => r u₀ * (g u₀ - mg) * (qdot u₀.1 ΔV - mq)) =
            fun u₀ => (r u₀ * (g u₀ * qdot u₀.1 ΔV) + (-mq) * (r u₀ * g u₀)) +
              ((-mg) * (r u₀ * qdot u₀.1 ΔV) + (mg * mq) * r u₀) := by funext u₀; ring
        have hi_c1 : Integrable (fun u₀ => (-mq) * (r u₀ * g u₀)) (su2VmfMeasure Veff) := hi_rg.const_mul (-mq)
        have hi_c2 : Integrable (fun u₀ => (-mg) * (r u₀ * qdot u₀.1 ΔV)) (su2VmfMeasure Veff) := hi_rq.const_mul (-mg)
        have hi_c3 : Integrable (fun u₀ => (mg * mq) * r u₀) (su2VmfMeasure Veff) := hi_r.const_mul (mg * mq)
        rw [hrew,
          integral_add (f := fun u₀ => r u₀ * (g u₀ * qdot u₀.1 ΔV) + (-mq) * (r u₀ * g u₀))
            (g := fun u₀ => (-mg) * (r u₀ * qdot u₀.1 ΔV) + (mg * mq) * r u₀)
            (hi_rgq.add hi_c1) (hi_c2.add hi_c3),
          integral_add (f := fun u₀ => r u₀ * (g u₀ * qdot u₀.1 ΔV))
            (g := fun u₀ => (-mq) * (r u₀ * g u₀)) hi_rgq hi_c1,
          integral_add (f := fun u₀ => (-mg) * (r u₀ * qdot u₀.1 ΔV))
            (g := fun u₀ => (mg * mq) * r u₀) hi_c2 hi_c3,
          integral_const_mul, integral_const_mul, integral_const_mul, hr_one]
        ring
      rw [hpert_expand, ← h1, ← h2, ← h3]
      change ((∫ u₀ : SU2, g u₀ * qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) * D t -
        N t * (∫ u₀ : SU2, qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar)) / (D t) ^ 2 =
        (∫ u₀ : SU2, g u₀ * qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) / D t -
        (N t / D t) * ((∫ u₀ : SU2, qdot u₀.1 ΔV * Ψ u₀ * Real.exp (qdot u₀.1 (Vt t)) ∂su2Haar) / D t)
      field_simp [(hD_pos t).ne']
    rw [hEq_cov]
    -- Bound `|pertCov (su2VmfMeasure Veff) r g (qdot · ΔV)| ≤ plaqW1Coeff β M * Lg * ‖ΔV‖`!
    rcases hLg_nn.eq_or_lt with hLg0 | hLg_pos
    · have hg_const : ∀ u₀ : SU2, g u₀ = g 1 := fun u₀ => by
        have h := hg_lip 1 u₀; rw [← hLg0, zero_mul] at h
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
      have hpert0 : pertCov (su2VmfMeasure Veff) r g (fun u₀ => qdot u₀.1 ΔV) = 0 := by
        unfold pertCov pertMean
        have hm : (∫ u₀, r u₀ * g u₀ ∂(su2VmfMeasure Veff)) = g 1 := by
          have hrew : (fun u₀ : SU2 => r u₀ * g u₀) = fun u₀ => g 1 * r u₀ := by funext u₀; rw [hg_const u₀]; ring
          rw [hrew, integral_const_mul, hr_one, mul_one]
        rw [hm]
        have hzero : ∀ ω : SU2,
            r ω * (g ω - g 1) * (qdot ω.1 ΔV - ∫ x, r x * qdot x.1 ΔV ∂(su2VmfMeasure Veff)) = 0 := fun ω => by
          rw [hg_const ω]; ring
        simp_rw [hzero]; exact integral_zero _ _
      rw [hpert0, abs_zero]
      dsimp only [Cbd]; rw [← hLg0, mul_zero, zero_mul]
    · -- Scale `f := g / Lg` (chordal 1-Lipschitz!) and apply `perturbed_vmf_cov_stability`:
      let f : SU2 → ℝ := fun u₀ => g u₀ / Lg
      have hf_c : Continuous f := hg_c.div_const Lg
      have hf_lip1 : ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v := fun u v => by
        dsimp only [f]; rw [← sub_div, abs_div, abs_of_pos hLg_pos, div_le_iff₀ hLg_pos, mul_comm]
        exact hg_lip v u
      have hf_lip1' : ∀ u v : SU2, |f u - f v| ≤ 1 * su2ChordDist u v := fun u v => by simpa using hf_lip1 u v
      have hε_nn : 0 ≤ plaqEps β M := by
        unfold plaqEps
        have hd_nn : 0 ≤ plaqDelta β M := plaqDelta_nonneg hβ0
        have h1md : 0 < 1 - plaqDelta β M := by linarith
        positivity
      have hcov0 : |probCov (su2VmfMeasure Veff) f (fun u₀ => qdot u₀.1 ΔV)| ≤
          (1 / 4) * Real.sqrt (qnormSq ΔV) := by
        simpa using su2_vmf_cov_le_quarter_of_w1 hW1 Veff ΔV zero_le_one hf_lip1'
      have hvarF : probVar (su2VmfMeasure Veff) f ≤ 1 / 3 := by
        have h1 := su2_vmf_poincare_three_all_lip Veff hf_lip1
        have heq : probVar (su2VmfMeasure Veff) f = su2Var Veff f := by
          unfold probVar probMean su2Var
          rw [integral_su2VmfMeasure, integral_su2VmfMeasure]
        rwa [heq]
      have hvarG : probVar (su2VmfMeasure Veff) (fun u₀ => qdot u₀.1 ΔV) ≤
          (1 / 4) * Real.sqrt (qnormSq ΔV) ^ 2 := by
        have hqlip : ∀ u v : SU2, |qdot u.1 ΔV - qdot v.1 ΔV| ≤ Real.sqrt (qnormSq ΔV) * su2ChordDist u v := fun u v => by
          have hsub : qdot u.1 ΔV - qdot v.1 ΔV = qdot (u.1 - v.1) ΔV := by
            unfold qdot; simp only [Pi.sub_apply]; ring
          rw [hsub]
          have hcs := qdot_sq_le (u.1 - v.1) ΔV
          have hsq : |qdot (u.1 - v.1) ΔV| ^ 2 ≤
              (Real.sqrt (qnormSq ΔV) * su2ChordDist u v) ^ 2 := by
            unfold su2ChordDist
            rw [sq_abs, mul_pow, Real.sq_sqrt (qnormSq_nonneg ΔV), Real.sq_sqrt (qnormSq_nonneg _)]
            linarith
          have hle := sq_le_sq.mp hsq
          rwa [abs_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (su2ChordDist_nonneg u v))] at hle
        have hc := su2_vmf_cov_le_quarter_of_w1 hW1 Veff ΔV (Real.sqrt_nonneg _) hqlip
        have hveq : probVar (su2VmfMeasure Veff) (fun u₀ => qdot u₀.1 ΔV) =
            probCov (su2VmfMeasure Veff) (fun u₀ => qdot u₀.1 ΔV) (fun u₀ => qdot u₀.1 ΔV) := by
          unfold probVar probCov; congr 1; funext u₀; ring
        rw [hveq]
        exact (le_abs_self _).trans (by linarith [hc, show (1 / 4) * Real.sqrt (qnormSq ΔV) * Real.sqrt (qnormSq ΔV) = (1 / 4) * Real.sqrt (qnormSq ΔV) ^ 2 by ring])
      have hmemLp2 : ∀ {h : SU2 → ℝ}, Continuous h → MemLp h 2 (su2VmfMeasure Veff) := by
        intro h hh
        obtain ⟨u_b, _, hu_b⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SU2)) hh.abs.continuousOn
        exact MemLp.of_bound hh.aestronglyMeasurable |h u_b|
          (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hu_b (Set.mem_univ u))
      have hstab := (perturbed_vmf_cov_stability (μ := su2VmfMeasure Veff)
        (r := r) (f := f) (g := fun u₀ => qdot u₀.1 ΔV) (δR := fun _ => 0)
        hε_nn (Real.sqrt_nonneg _) le_rfl hr_cont.aestronglyMeasurable
        (fun u₀ => (hr_pos u₀).le) hr_bd hr_one
        (hmemLp2 hf_c) (hmemLp2 (continuous_qdot_su2 ΔV))
        aestronglyMeasurable_const (fun _ => by simp) hcov0 hvarF hvarG).1
      -- Rescale `pertCov ... g ... = Lg * pertCov ... f ...`:
      have hscale : pertCov (su2VmfMeasure Veff) r g (fun u₀ => qdot u₀.1 ΔV) =
          Lg * pertCov (su2VmfMeasure Veff) r f (fun u₀ => qdot u₀.1 ΔV) := by
        unfold pertCov pertMean
        have hmg : (∫ u₀, r u₀ * g u₀ ∂(su2VmfMeasure Veff)) = Lg * ∫ u₀, r u₀ * f u₀ ∂(su2VmfMeasure Veff) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
          dsimp only [f]; field_simp [hLg_pos.ne']
        rw [hmg]
        conv_rhs => rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
        dsimp only [f]; field_simp [hLg_pos.ne']
      rw [hscale, abs_mul, abs_of_pos hLg_pos]
      have hmul := mul_le_mul_of_nonneg_left hstab hLg_pos.le
      dsimp only [Cbd]; unfold plaqW1Coeff; linarith
  -- Apply MVT on `[0, 1]`:
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hQ_deriv t ht).1.hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using (hQ_deriv t ht).2)
    (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hQ1, hQ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

end Plaq4NonAdditive

end Results.YMLiteral4DSU2
