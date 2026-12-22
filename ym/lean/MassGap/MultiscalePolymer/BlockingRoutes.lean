module

public import MassGap.ClayTrack.ClayRoutes
public import MassGap.MultiscalePolymer.KoteckyPreiss
public import MassGap.MultiscalePolymer.ExactBlocking
public import MassGap.MultiscalePolymer.ScaleStep

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped Classical
open MeasureTheory Set Real Topology Filter Metric Finset BigOperators
open YMMassGap.ContinuumTarget YMMassGap.RigidityStep YMMassGap.Torus YMMassGap.ClayTrack

namespace YMMassGap.MultiscalePolymer

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance mpBorelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance mpBorelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

section ClayExactBlocking

def adjointBlockKernel (g : Gauge) (κ : ℝ) (h : g.G) : ℝ :=
  Real.exp (-(κ * (Torus.Lie.adjoint g).E h))

lemma adjointBlockKernel_cont (g : Gauge) (κ : ℝ) : Continuous (adjointBlockKernel g κ) :=
  (continuous_const.mul (Torus.Lie.adjoint g).cont).neg.rexp

lemma adjointBlockKernel_pos (g : Gauge) (κ : ℝ) (h : g.G) : 0 < adjointBlockKernel g κ h :=
  Real.exp_pos _

lemma adjointBlockKernel_inv (g : Gauge) (κ : ℝ) (h : g.G) :
    adjointBlockKernel g κ h⁻¹ = adjointBlockKernel g κ h := by
  unfold adjointBlockKernel
  rw [(Torus.Lie.adjoint g).inv]

lemma adjointBlockKernel_conj (g : Gauge) (κ : ℝ) (a b : g.G) :
    adjointBlockKernel g κ (a * b * a⁻¹) = adjointBlockKernel g κ b := by
  unfold adjointBlockKernel
  rw [(Torus.Lie.adjoint g).cyc (a * b) a⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

theorem clay_adjoint_multiscale_blocking (g : Gauge) (κ : ℝ) (k n : ℕ) :
    let m := 2 ^ k
    let hm : 0 < m := pow_pos (by norm_num) k
    let fineN := m * (2 * n)
    let C := torusBlockTransport (G := g.G) hm (2 * n) (2 * n) (2 * n) (2 * n)
    let F : ℂ → (Sites fineN fineN fineN fineN × Fin 4 → g.G) → ℂ := fun z U =>
      Complex.exp (-((energy (Action.none g.G) (shift fineN fineN fineN fineN) U : ℂ) +
        z * (energy (Torus.Lie.adjoint g) (shift fineN fineN fineN fineN) U : ℂ)))
    (∀ z : ℂ,
      partition (Action.none g.G) (Torus.Lie.adjoint g) (Torus.haar g.G) (2 ^ k * n) z =
        ∫ V, fluctWeight (Torus.haar g.G) (adjointBlockKernel g κ) C (F z) V
          ∂(links (Torus.haar g.G) (Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4))) ∧
    (∀ V, Differentiable ℂ (fun z => fluctWeight (Torus.haar g.G) (adjointBlockKernel g κ) C (F z) V)) ∧
    (∀ (z : ℂ) (gt : Sites (2 * n) (2 * n) (2 * n) (2 * n) → g.G) V,
      fluctWeight (Torus.haar g.G) (adjointBlockKernel g κ) C (F z)
        (gaugeTransform (shift (2 * n) (2 * n) (2 * n) (2 * n)) gt V) =
      fluctWeight (Torus.haar g.G) (adjointBlockKernel g κ) C (F z) V) := by
  have hblk := torus_exact_blocking (Action.none g.G) (Torus.Lie.adjoint g) (Torus.haar g.G)
    (adjointBlockKernel_cont g κ) (adjointBlockKernel_pos g κ)
    (adjointBlockKernel_inv g κ) (adjointBlockKernel_conj g κ)
    (pow_pos (by norm_num : (0 : ℕ) < 2) k) n
  refine ⟨hblk.1, hblk.2.1, ?_⟩
  exact hblk.2.2 (fun _ => rfl) (fun _ => rfl)

end ClayExactBlocking

section KPToClayBridges

def path_of_kp_polymer
    {r a Cv c : ℝ} {t₀ : ℕ}
    (Z : ℝ → ThermalBridge.Table)
    (htori : ∀ s ∈ Icc (0 : ℝ) 1, Nonempty (Gromov.Quantum.Thermal.Tori (Z s)))
    (hstart : ∀ s, 0 ≤ s → s ≤ a → ThermalBridge.defect (Z s) t₀ ≤ 1 / 1000)
    (hc : 0 ≤ c)
    (hkp : ∀ (k : ℕ) (s₀ : ℝ), 0 ≤ s₀ → s₀ ≤ 1 →
      ∃ (V₁ Γ₁ V₂ Γ₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁) (_ : DecidableEq Γ₁)
        (_ : Fintype V₂) (_ : DecidableEq V₂) (_ : DecidableEq Γ₂)
        (supp₁ : Γ₁ → Finset V₁) (U₁ Λ₁ : Finset Γ₁) (w₁ : ℂ → Γ₁ → ℂ)
        (supp₂ : Γ₂ → Finset V₂) (U₂ Λ₂ : Finset Γ₂) (w₂ : ℂ → Γ₂ → ℂ),
        Λ₁ ⊆ U₁ ∧ Λ₂ ⊆ U₂ ∧
        (Fintype.card V₁ : ℝ) ≤ Cv * (rung k : ℝ) ^ 4 ∧
        (Fintype.card V₂ : ℝ) ≤ 81 * Cv * (rung k : ℝ) ^ 4 ∧
        (∀ γ ∈ U₁, DifferentiableOn ℂ (fun z => w₁ z γ) (ball (s₀ : ℂ) r)) ∧
        (∀ γ ∈ U₂, DifferentiableOn ℂ (fun z => w₂ z γ) (ball (s₀ : ℂ) r)) ∧
        (∀ z ∈ ball (s₀ : ℂ) r, KPCond supp₁ U₁ (w₁ z) (fun _ => c)) ∧
        (∀ z ∈ ball (s₀ : ℂ) r, KPCond supp₂ U₂ (w₂ z) (fun _ => c)) ∧
        (∀ x : ℝ, |x - s₀| < r →
          81 * kpLog supp₁ (w₁ x) Λ₁ - kpLog supp₂ (w₂ x) Λ₂ =
            ((ThermalBridge.pressure (Z x) (rung k) : ℝ) : ℂ))) :
    Torus.Path r a (162 * Cv * c) t₀ where
  Z := Z
  tori := htori
  start := hstart
  extend := by
    intro k s₀ hs₀0 hs₀1
    rcases hkp k s₀ hs₀0 hs₀1 with
      ⟨V₁, Γ₁, V₂, Γ₂, _, _, _, _, _, _, supp₁, U₁, Λ₁, w₁, supp₂, U₂, Λ₂, w₂,
        hΛ₁, hΛ₂, hV₁, hV₂, hw₁, hw₂, hKP₁, hKP₂, hreal⟩
    let F : ℂ → ℂ := fun z => 81 * kpLog supp₁ (w₁ z) Λ₁ - kpLog supp₂ (w₂ z) Λ₂
    refine ⟨F, ?_, ?_, hreal⟩
    · exact ((differentiableOn_kpLog isOpen_ball hw₁ hKP₁ hΛ₁).const_mul 81).sub
        (differentiableOn_kpLog isOpen_ball hw₂ hKP₂ hΛ₂)
    · intro z hz
      have h1 := norm_kpLog_le (hKP₁ z hz) hΛ₁
      have h2 := norm_kpLog_le (hKP₂ z hz) hΛ₂
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
      calc ‖F z‖
          ≤ ‖(81 : ℂ) * kpLog supp₁ (w₁ z) Λ₁‖ + ‖kpLog supp₂ (w₂ z) Λ₂‖ := norm_sub_le _ _
        _ = 81 * ‖kpLog supp₁ (w₁ z) Λ₁‖ + ‖kpLog supp₂ (w₂ z) Λ₂‖ := by
            rw [norm_mul, Complex.norm_ofNat]
        _ ≤ 81 * ((Fintype.card V₁ : ℝ) * c) + ((Fintype.card V₂ : ℝ) * c) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        _ ≤ 81 * ((Cv * (rung k : ℝ) ^ 4) * c) + ((81 * Cv * (rung k : ℝ) ^ 4) * c) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV₁ hc) (by norm_num)
            · exact mul_le_mul_of_nonneg_right hV₂ hc
        _ = 162 * Cv * c * (rung k : ℝ) ^ 4 := by ring

theorem test_of_kp_mass_margin
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (t : ℕ)
    {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ Λ₁ : Finset Γ₁} {w₁ : Γ₁ → ℝ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ Λ₂ : Finset Γ₂} {w₂ : Γ₂ → ℝ}
    {c μ e_bulk : ℝ} {L : ℕ}
    (hM₁ : KPMargin supp₁ U₁ (fun γ => (w₁ γ : ℂ)) c μ)
    (hM₂ : KPMargin supp₂ U₂ (fun γ => (w₂ γ : ℂ)) c μ)
    (hΛ₁ : Λ₁ ⊆ U₁) (hΛ₂ : Λ₂ ⊆ U₂)
    (hrep₁ : torus A ν (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t)) (2 * t) =
      Real.exp e_bulk * (polymerZ (overlap supp₁) (fun γ => (w₁ γ : ℂ)) Λ₁).re)
    (hrep₂ : torus A ν (2 * (3 * t)) (2 * (3 * t)) (2 * (3 * t)) (2 * (2 * t)) =
      Real.exp (2 * e_bulk) * (polymerZ (overlap supp₂) (fun γ => (w₂ γ : ℂ)) Λ₂).re)
    (hmatch : ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      (2 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L),
            kpCluster supp₁ (scaleW supp₁ (fun γ => (w₁ γ : ℂ)) ζ) Λ₁ A =
      (1 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L),
            kpCluster supp₂ (scaleW supp₂ (fun γ => (w₂ γ : ℂ)) ζ) Λ₂ A)
    (hsmall : (2 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c *
      Real.exp (-(μ * (L : ℝ))) ≤ 1 / 1000) :
    Test (table A ν) t := by
  obtain ⟨hpos₁, hlog₁⟩ := kpLog_ofReal hM₁.kpCond_one hΛ₁
  obtain ⟨hpos₂, hlog₂⟩ := kpLog_ofReal hM₂.kpCond_one hΛ₂
  have hdec := kp_defect_exp_decay hM₁ hM₂ hΛ₁ hΛ₂ (2 : ℂ) (1 : ℂ) hmatch
  have hdef_eq :
      ((ThermalBridge.defect (table A ν) t : ℝ) : ℂ) =
      (2 : ℂ) * kpLog supp₁ (fun γ => (w₁ γ : ℂ)) Λ₁ -
      (1 : ℂ) * kpLog supp₂ (fun γ => (w₂ γ : ℂ)) Λ₂ := by
    rw [hlog₁, hlog₂]
    unfold ThermalBridge.defect table
    rw [hrep₁, hrep₂, Real.log_mul (Real.exp_pos _).ne' hpos₁.ne', Real.log_exp,
      Real.log_mul (Real.exp_pos _).ne' hpos₂.ne', Real.log_exp]
    push_cast
    ring
  have habs : |ThermalBridge.defect (table A ν) t| ≤
      (2 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c * Real.exp (-(μ * (L : ℝ))) := by
    have hnorm : ‖((ThermalBridge.defect (table A ν) t : ℝ) : ℂ)‖ =
        |ThermalBridge.defect (table A ν) t| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hdef_eq]
    simpa only [Complex.norm_ofNat, norm_one, one_mul] using hdec
  unfold RigidityStep.Test
  exact (le_abs_self _).trans (habs.trans hsmall)

def refinement_of_multiscale_kp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν]
    (A : ℕ → Action G) {t : ℕ} (ht : 3 ≤ t) {ε₀ r : ℝ}
    (hε₀ : 0 ≤ ε₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k : ℕ, number (A (k + 1)) ν (2 ^ (k + 1) * t) ≤
      number (A k) ν (2 ^ k * t) + ε₀ * r ^ k)
    (hinit : number (A 0) ν t + ε₀ / (1 - r) ≤ 1 / 1000) :
    Torus.Refinement ν where
  A := A
  t := t
  ht := ht
  ε k := ε₀ * r ^ k
  compare := hstep
  budget := by
    intro m
    have hgeom : ∑ k ∈ Finset.range m, ε₀ * r ^ k ≤ ε₀ / (1 - r) := by
      rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
      have h1r : 0 < 1 - r := by linarith
      have hrpow : 0 ≤ r ^ m := pow_nonneg hr0 m
      have hdiv : (r ^ m - 1) / (r - 1) ≤ 1 / (1 - r) := by
        have heq : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
          have : r - 1 = -(1 - r) := by ring
          rw [this, div_neg]
          ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) h1r.le
      calc ε₀ * ((r ^ m - 1) / (r - 1))
          ≤ ε₀ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hdiv hε₀
        _ = ε₀ / (1 - r) := by ring
    linarith

theorem response_bound_of_kp_cauchy
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (D : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (k : ℕ) {b ρ c μ : ℝ}
    (hρ : 0 < ρ)
    {V₁ Γ₁ V₂ Γ₂ : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq Γ₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq Γ₂]
    {supp₁ : Γ₁ → Finset V₁} {U₁ Λ₁ : Finset Γ₁} {w₁ : ℂ → Γ₁ → ℂ}
    {supp₂ : Γ₂ → Finset V₂} {U₂ Λ₂ : Finset Γ₂} {w₂ : ℂ → Γ₂ → ℂ}
    (hΛ₁ : Λ₁ ⊆ U₁) (hΛ₂ : Λ₂ ⊆ U₂)
    (hw₁ : ∀ γ ∈ U₁, DifferentiableOn ℂ (fun z => w₁ z γ) (ball (b : ℂ) ρ))
    (hw₂ : ∀ γ ∈ U₂, DifferentiableOn ℂ (fun z => w₂ z γ) (ball (b : ℂ) ρ))
    (hM₁ : ∀ z ∈ ball (b : ℂ) ρ, KPMargin supp₁ U₁ (w₁ z) c μ)
    (hM₂ : ∀ z ∈ ball (b : ℂ) ρ, KPMargin supp₂ U₂ (w₂ z) c μ)
    {L : ℕ}
    (hmatch : ∀ z ∈ ball (b : ℂ) ρ, ∃ δ₀ > 0, ∀ ζ : ℂ, ‖ζ‖ < δ₀ →
      (81 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₁).powerset.filter (fun A => A.card < L),
            kpCluster supp₁ (scaleW supp₁ (w₁ z) ζ) Λ₁ A =
      (1 : ℂ) * ∑ A ∈ (Finset.univ : Finset V₂).powerset.filter (fun A => A.card < L),
            kpCluster supp₂ (scaleW supp₂ (w₂ z) ζ) Λ₂ A)
    (hagree : ∀ x : ℝ, |x - b| < ρ →
      (81 : ℂ) * kpLog supp₁ (w₁ x) Λ₁ - (1 : ℂ) * kpLog supp₂ (w₂ x) Λ₂ =
        ((Torus.reading D ν k x : ℝ) : ℂ)) :
    groupResponse D ν k b ≤
      2 * ((81 * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) * c *
        Real.exp (-(μ * (L : ℝ)))) / ρ := by
  let f : ℂ → ℂ := fun z => (81 : ℂ) * kpLog supp₁ (w₁ z) Λ₁ - (1 : ℂ) * kpLog supp₂ (w₂ z) Λ₂
  have hcauchy := kp_defect_cauchy_deriv hρ hΛ₁ hΛ₂ hw₁ hw₂ hM₁ hM₂ (81 : ℂ) (1 : ℂ) hmatch
  have hKP1 : ∀ z ∈ ball (b : ℂ) ρ, KPCond supp₁ U₁ (w₁ z) (fun _ => c) := fun z hz =>
    (hM₁ z hz).kpCond_one
  have hKP2 : ∀ z ∈ ball (b : ℂ) ρ, KPCond supp₂ U₂ (w₂ z) (fun _ => c) := fun z hz =>
    (hM₂ z hz).kpCond_one
  have hd_f : DifferentiableAt ℂ f (b : ℂ) :=
    (((differentiableOn_kpLog isOpen_ball hw₁ hKP1 hΛ₁).const_mul 81).sub
      ((differentiableOn_kpLog isOpen_ball hw₂ hKP2 hΛ₂).const_mul 1)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))

  have hd_real_f : HasDerivAt (fun x : ℝ => f (x : ℂ)) (deriv f (b : ℂ)) b :=
    hd_f.hasDerivAt.comp_ofReal
  have hd_reading : HasDerivAt (fun x : ℝ => ((Torus.reading D ν k x : ℝ) : ℂ))
      ((groupResponse D ν k b : ℝ) : ℂ) b := by
    have h1 := hasDerivAt_reading_general D ν k b
    exact h1.ofReal_comp
  have heq_nhds : (fun x : ℝ => f (x : ℂ)) =ᶠ[𝓝 b]
      (fun x : ℝ => ((Torus.reading D ν k x : ℝ) : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds b hρ] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    exact hagree x hx
  have hderiv_eq : deriv f (b : ℂ) = ((groupResponse D ν k b : ℝ) : ℂ) :=
    (hd_real_f.congr_of_eventuallyEq heq_nhds.symm).unique hd_reading
  have hle_norm : groupResponse D ν k b ≤ ‖deriv f (b : ℂ)‖ := by
    rw [hderiv_eq, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  refine hle_norm.trans ?_
  simpa only [f, Complex.norm_ofNat, norm_one, one_mul] using hcauchy

end KPToClayBridges

section MasterClayAssembly

inductive MultiscalePolymerCompletion {g : Gauge} {R : Reference g} (Q : Theory R) : Prop

  | via_kp_blocked_paths (r a C ℓ : ℝ) (t₀ : ℕ)
      (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1) (hC : 0 < C) (h₀ : 3 ≤ t₀)
      (hMatch : ∀ (t : ℕ) (ht : 3 ≤ t),
        ∃ (D : Torus.Blocked (Torus.haar g.G) r a C ℓ t₀),
          ∀ (test : ∀ i, Test (table (D.A i) (Torus.haar g.G)) (D.m i * t)),
          ∃ (n : ℕ → ℕ) (hn : ∀ i, 3 * (D.m i * t) ≤ n i) (s : ℝ),
            Nonempty (Torus.Match Q.sector (Final.tests Q) (D.cutoff ht test n hn) s (2 * ℓ * t)))

  | via_kp_direct_box (C : ℕ → Torus.Cutoff (Torus.haar g.G)) (s τ : ℝ)
      (hMatch : Nonempty (Torus.Match Q.sector (Final.tests Q) C s τ))

  | via_kp_refinement (F : Torus.Refinement (Torus.haar g.G))
      (a s : ℝ) (ha : 0 < a) (n : ℕ → ℕ) (hn : ∀ k, 3 * (2 ^ k * F.t) ≤ n k)
      (hMatch : Nonempty (Torus.Match Q.sector (Final.tests Q)
        (F.cutoff a ha n hn) s (2 * a * F.t)))

  | via_kp_cauchy_ladder (D : Action g.G) (C : ℝ) (hC : 0 < C)
      (b B a : ℕ → ℝ) (m n : ℕ → ℕ)
      (hb : ∀ k, b k ∈ Icc 0 (B k)) (ha : ∀ k, 0 < a k)
      (hm : ∀ k, 1000 * b k * C < m k) (hn : ∀ k, 3 * rung (m k) ≤ n k)
      (marginal : ∀ k j : ℕ, ∀ z ∈ Icc 0 (B k), Torus.reading D (Torus.haar g.G) j z ≤ 3 / 2000 →
        groupResponse D (Torus.haar g.G) j z ≤ C)
      (s τ : ℝ)
      (hMatch : Nonempty (Torus.Match Q.sector (Final.tests Q)
        (fun k => clayCutoffOfLadder g D hC (marginal k) (hb k) (ha k) (hm k) (hn k)) s τ))

theorem clay_problem_of_multiscale_polymer
    (tables : (g : Gauge) → Reference g) (present : Nonempty Gauge)
    (build : ∀ g : Gauge, ∃ Q : Theory (tables g), MultiscalePolymerCompletion Q) :
    Final.Problem tables := by
  refine Final.problem_of_boxes tables present fun g => ?_
  obtain ⟨Q, hcomp⟩ := build g
  rcases hcomp with
    ⟨r, a, C, ℓ, t₀, hr, ha, ha', hC, h₀, hMatch⟩ |
    ⟨C, s, τ, hMatch⟩ |
    ⟨F, a, s, ha, n, hn, hMatch⟩ |
    ⟨D, C, hC, b, B, a, m, n, hb, ha, hm, hn, marginal, s, τ, hMatch⟩
  · obtain ⟨t, ht, hblock⟩ := Torus.blocked_passes (Torus.haar g.G) (ℓ := ℓ) hr ha ha' hC h₀
    obtain ⟨D, hM⟩ := hMatch t ht
    obtain ⟨n, hn, s, hM'⟩ := hM (hblock D)
    exact ⟨Q, D.cutoff ht (hblock D) n hn, s, 2 * ℓ * t, hM'⟩
  · exact ⟨Q, C, s, τ, hMatch⟩
  · exact ⟨Q, F.cutoff a ha n hn, s, 2 * a * F.t, hMatch⟩
  · exact ⟨Q, fun k => clayCutoffOfLadder g D hC (marginal k) (hb k) (ha k) (hm k) (hn k),
      s, τ, hMatch⟩

end MasterClayAssembly

end YMMassGap.MultiscalePolymer
