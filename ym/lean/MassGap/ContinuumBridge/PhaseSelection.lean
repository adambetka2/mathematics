module

public import MassGap.Final
public import MassGap.ContinuumBridge.PeriodicBridge

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge

section LossCenter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem loss_center_eq (S : Sector H) (y : H) {h t : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    YMMassGap.Periods.loss S (S.center y) h t = YMMassGap.Periods.loss S y h t := by
  have := S.finite y
  have := S.finite (S.center y)
  have hd : IsFiniteMeasure (ENNReal.ofReal (‖inner ℂ S.Ω y‖ ^ 2) • Measure.dirac (0 : X)) :=
    ⟨by simp⟩
  let g : X → ℝ := fun p => Real.exp (-p 0 * t) * (1 - Real.exp (-p 0 * h))
  have hi_c : Integrable g (S.law (S.center y)) :=
    YMMassGap.Periods.integrable_loss S (S.center y) ht hh
  have hi_d : Integrable g (ENNReal.ofReal (‖inner ℂ S.Ω y‖ ^ 2) • Measure.dirac (0 : X)) := by
    have hdir : Integrable g (Measure.dirac (0 : X)) := integrable_dirac (by simp [g])
    exact hdir.smul_measure ENNReal.ofReal_ne_top
  rw [YMMassGap.Periods.loss_formula S (S.center y) ht hh,
    YMMassGap.Periods.loss_formula S y ht hh, S.law_split y,
    integral_add_measure hi_c hi_d, integral_smul_measure, integral_dirac]
  simp [g]

end LossCenter

section ClusteringPhaseSelection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Type*} [MeasurableSpace A]

theorem tendsto_diag_atTop_vac_sq (S : Sector H) (x : H) :
    Tendsto (fun u : ℝ => YMMassGap.SelfRotor.diag S x u) atTop
      (𝓝 (‖inner ℂ S.Ω x‖ ^ 2)) := by
  have := S.finite x
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  have : IsFiniteMeasure ((S.law x).map (fun p : X => p 0)) :=
    Measure.isFiniteMeasure_map (S.law x) (fun p : X => p 0)
  have hlim := tendsto_laplace_atTop_atom_zero (energy_marginal_nonneg S x)
  have hreal : ((S.law x).map (fun p : X => p 0)).real {0} = ‖inner ℂ S.Ω x‖ ^ 2 := by
    rw [Measure.real_def, Measure.map_apply hmeas (measurableSet_singleton (0 : ℝ))]
    exact S.atom x
  rw [hreal] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [integral_map hmeas.aemeasurable
    (show Continuous (fun E : ℝ => Real.exp (-u * E)) by fun_prop).aestronglyMeasurable,
    YMMassGap.SelfRotor.diag, S.laplace x hu]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  congr 1
  ring

theorem tendsto_mixture_diag_atTop {μ : Measure A}
    (S : A → Sector H) (x : A → H)
    (hmeas : ∀ u : ℝ, 0 ≤ u → AEStronglyMeasurable (fun a => YMMassGap.SelfRotor.diag (S a) (x a) u) μ)
    (hbound : Integrable (fun a => ‖x a‖ ^ 2) μ) :
    Tendsto (fun u : ℝ => ∫ a, YMMassGap.SelfRotor.diag (S a) (x a) u ∂μ) atTop
      (𝓝 (∫ a, ‖inner ℂ (S a).Ω (x a)‖ ^ 2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖x a‖ ^ 2) ?_ ?_ hbound ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact hmeas u hu
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    refine Eventually.of_forall fun a => ?_
    have hnn : 0 ≤ YMMassGap.SelfRotor.diag (S a) (x a) u := (S a).nonneg (x a) hu
    have hle : YMMassGap.SelfRotor.diag (S a) (x a) u ≤ ‖x a‖ ^ 2 := by
      have h0 : ∀ᵐ p ∂(S a).law (x a), (0 : ℝ) ≤ p 0 := by
        filter_upwards [(S a).cone (x a)] with p hp using hp.1
      change (inner ℂ (x a) ((S a).T u (x a))).re ≤ ‖x a‖ ^ 2
      simpa [zero_mul, Real.exp_zero, one_mul] using (S a).decay_of_support h0 hu
    rw [Real.norm_of_nonneg hnn]
    exact hle
  · exact Eventually.of_forall fun a => tendsto_diag_atTop_vac_sq (S a) (x a)

theorem complex_variance_identity {μ : Measure A} [IsProbabilityMeasure μ]
    {f : A → ℂ} (hf_int : Integrable f μ) (hf_sq : Integrable (fun a => ‖f a‖ ^ 2) μ) :
    (∫ a, ‖f a - ∫ b, f b ∂μ‖ ^ 2 ∂μ) =
      (∫ a, ‖f a‖ ^ 2 ∂μ) - ‖∫ b, f b ∂μ‖ ^ 2 := by
  set c : ℂ := ∫ b, f b ∂μ
  have hpw (a : A) : ‖f a - c‖ ^ 2 = ‖f a‖ ^ 2 - 2 * (starRingEnd ℂ c * f a).re + ‖c‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hmid_int : Integrable (fun a => 2 * (starRingEnd ℂ c * f a).re) μ :=
    (Complex.reCLM.integrable_comp (hf_int.const_mul (starRingEnd ℂ c))).const_mul 2
  have hmid_val : (∫ a, 2 * (starRingEnd ℂ c * f a).re ∂μ) = 2 * ‖c‖ ^ 2 := by
    rw [integral_const_mul]
    have hre_int : (∫ a, (starRingEnd ℂ c * f a).re ∂μ) =
        Complex.reCLM (∫ a, starRingEnd ℂ c * f a ∂μ) :=
      Complex.reCLM.integral_comp_comm (hf_int.const_mul (starRingEnd ℂ c))
    rw [hre_int, integral_const_mul]
    change 2 * (starRingEnd ℂ c * c).re = 2 * ‖c‖ ^ 2
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  calc
    (∫ a, ‖f a - c‖ ^ 2 ∂μ)
      = ∫ a, ((‖f a‖ ^ 2 - 2 * (starRingEnd ℂ c * f a).re) + ‖c‖ ^ 2) ∂μ :=
          integral_congr_ae (Eventually.of_forall hpw)
    _ = (∫ a, (‖f a‖ ^ 2 - 2 * (starRingEnd ℂ c * f a).re) ∂μ) + ∫ _a, ‖c‖ ^ 2 ∂μ :=
          integral_add (hf_sq.sub hmid_int) (integrable_const _)
    _ = ((∫ a, ‖f a‖ ^ 2 ∂μ) - ∫ a, 2 * (starRingEnd ℂ c * f a).re ∂μ) + ‖c‖ ^ 2 := by
          rw [integral_sub hf_sq hmid_int, integral_const, probReal_univ, one_smul]
    _ = (∫ a, ‖f a‖ ^ 2 ∂μ) - ‖c‖ ^ 2 := by
          rw [hmid_val]
          ring

theorem clustering_collapses_phase_variance {μ : Measure A} [IsProbabilityMeasure μ]
    (S : A → Sector H) (x : A → H)
    (hmeas : ∀ u : ℝ, 0 ≤ u → AEStronglyMeasurable (fun a => YMMassGap.SelfRotor.diag (S a) (x a) u) μ)
    (hbound : Integrable (fun a => ‖x a‖ ^ 2) μ)
    (hvac_int : Integrable (fun a => inner ℂ (S a).Ω (x a)) μ)
    (hcluster : Tendsto (fun u : ℝ => ∫ a, YMMassGap.SelfRotor.diag (S a) (x a) u ∂μ) atTop
      (𝓝 (‖∫ a, inner ℂ (S a).Ω (x a) ∂μ‖ ^ 2))) :
    ∀ᵐ a ∂μ, inner ℂ (S a).Ω (x a) = ∫ b, inner ℂ (S b).Ω (x b) ∂μ := by
  have hsq_int : Integrable (fun a => ‖inner ℂ (S a).Ω (x a)‖ ^ 2) μ := by
    refine hbound.mono' (hvac_int.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : ‖inner ℂ (S a).Ω (x a)‖ ≤ ‖(S a).Ω‖ * ‖x a‖ := norm_inner_le_norm _ _
    rw [(S a).unit, one_mul] at hcs
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have heq : (∫ a, ‖inner ℂ (S a).Ω (x a)‖ ^ 2 ∂μ) =
      ‖∫ b, inner ℂ (S b).Ω (x b) ∂μ‖ ^ 2 :=
    tendsto_nhds_unique (tendsto_mixture_diag_atTop S x hmeas hbound) hcluster
  have hvar0 : (∫ a, ‖inner ℂ (S a).Ω (x a) - ∫ b, inner ℂ (S b).Ω (x b) ∂μ‖ ^ 2 ∂μ) = 0 := by
    rw [complex_variance_identity hvac_int hsq_int, heq, sub_self]
  have hdiff_int : Integrable (fun a => ‖inner ℂ (S a).Ω (x a) - ∫ b, inner ℂ (S b).Ω (x b) ∂μ‖ ^ 2) μ := by
    have hsub := hvac_int.sub (integrable_const (∫ b, inner ℂ (S b).Ω (x b) ∂μ))
    refine ((hsq_int.const_mul 2).add (integrable_const (2 * ‖∫ b, inner ℂ (S b).Ω (x b) ∂μ‖ ^ 2))).mono'
      (hsub.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri := norm_sub_le (inner ℂ (S a).Ω (x a)) (∫ b, inner ℂ (S b).Ω (x b) ∂μ)
    nlinarith [sq_nonneg (‖inner ℂ (S a).Ω (x a)‖ - ‖∫ b, inner ℂ (S b).Ω (x b) ∂μ‖),
      norm_nonneg (inner ℂ (S a).Ω (x a) - ∫ b, inner ℂ (S b).Ω (x b) ∂μ)]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hdiff_int).mp hvar0
  filter_upwards [hae0] with a ha
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha))

theorem clustering_unique_phase_selection [TopologicalSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {ι : Type*}
    (S : A → Sector H) (x : ι → A → H)
    (hmeas : ∀ i, ∀ u : ℝ, 0 ≤ u →
      AEStronglyMeasurable (fun a => YMMassGap.SelfRotor.diag (S a) (x i a) u) μ)
    (hbound : ∀ i, Integrable (fun a => ‖x i a‖ ^ 2) μ)
    (hvac_cont : ∀ i, Continuous (fun a => inner ℂ (S a).Ω (x i a)))
    (hvac_int : ∀ i, Integrable (fun a => inner ℂ (S a).Ω (x i a)) μ)
    (hcluster : ∀ i, Tendsto (fun u : ℝ => ∫ a, YMMassGap.SelfRotor.diag (S a) (x i a) u ∂μ) atTop
      (𝓝 (‖∫ a, inner ℂ (S a).Ω (x i a) ∂μ‖ ^ 2)))
    (hsep : ∀ a b : A, (∀ i, inner ℂ (S a).Ω (x i a) = inner ℂ (S b).Ω (x i b)) → a = b) :
    ∀ a b : A, a = b := by
  intro a b
  apply hsep a b
  intro i
  have hae := clustering_collapses_phase_variance S (x i) (hmeas i) (hbound i) (hvac_int i) (hcluster i)
  have hconst : (fun α => inner ℂ (S α).Ω (x i α)) = fun _ => ∫ c, inner ℂ (S c).Ω (x i c) ∂μ :=
    Measure.eq_of_ae_eq hae (hvac_cont i) continuous_const
  exact (congrFun hconst a).trans (congrFun hconst b).symm

end ClusteringPhaseSelection

section SubsequenceSelection

theorem tendsto_of_unique_subsequential_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {u : ℕ → E} {L : E}
    (hbdd : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C)
    (huniq : ∀ (φ : ℕ → ℕ) (L' : E), StrictMono φ →
      Tendsto (u ∘ φ) atTop (𝓝 L') → L' = L) :
    Tendsto u atTop (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ ε ≤ dist (u n) L := hbad k
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0))
    (fun _ prev => Classical.choose (hex (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    change φ k < Classical.choose (hex (φ k + 1))
    exact Nat.lt_of_succ_le (Classical.choose_spec (hex (φ k + 1))).1
  have hφ_far (k : ℕ) : ε ≤ dist (u (φ k)) L := by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (φ k + 1))).2
  obtain ⟨C, hC⟩ := hbdd
  have hmem (k : ℕ) : u (φ k) ∈ Metric.closedBall (0 : E) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC (φ k)
  obtain ⟨L', _, ψ, hψ_strict, hψ_lim⟩ :=
    (isCompact_closedBall (0 : E) C).tendsto_subseq hmem
  have hcomp_lim : Tendsto (u ∘ (φ ∘ ψ)) atTop (𝓝 L') := hψ_lim
  have hEq : L' = L := huniq (φ ∘ ψ) L' (hφ_strict.comp hψ_strict) hcomp_lim
  rw [hEq] at hψ_lim
  have hdist0 : Tendsto (fun k => dist (u (φ (ψ k))) L) atTop (𝓝 0) := by
    simpa [dist_self] using hψ_lim.dist (tendsto_const_nhds (x := L))
  have hge : ε ≤ 0 := ge_of_tendsto hdist0 (Eventually.of_forall fun k => hφ_far (ψ k))
  linarith

def cubes_subseq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {α β : ℝ} (D : Torus.Cubes ν α β) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Torus.Cubes ν α β where
  A i := D.A (φ i)
  p i := D.p (φ i)
  B i := D.B (φ i)
  test i := D.test (φ i)
  large := D.large.comp hφ.tendsto_atTop
  bound := D.bound
  fourfold i k hk := D.fourfold (φ i) k hk
  first := D.first.comp hφ.tendsto_atTop
  second := D.second.comp hφ.tendsto_atTop

theorem subsequence_selects_same_phase {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Sector H) (G : ℕ → H → ℝ → ℝ)
    (hbdd : ∀ y t, ∃ C : ℝ, ∀ k, ‖G k y t‖ ≤ C)
    (hunique_phase : ∀ (y : H) (t : ℝ) (φ : ℕ → ℕ) (L' : ℝ),
      StrictMono φ → Tendsto (fun k => G (φ k) y t) atTop (𝓝 L') →
        L' = YMMassGap.SelfRotor.diag S y t) :
    (∀ (y : H) (t : ℝ) (φ : ℕ → ℕ) (L' : ℝ),
      StrictMono φ → Tendsto (fun k => G (φ k) y t) atTop (𝓝 L') →
      L' = YMMassGap.SelfRotor.diag S y t) ∧
    (∀ y t, Tendsto (fun k => G k y t) atTop (𝓝 (YMMassGap.SelfRotor.diag S y t))) :=
  ⟨hunique_phase, fun y t =>
    tendsto_of_unique_subsequential_limit (hbdd y t) (hunique_phase y t)⟩

end SubsequenceSelection

section SinglePhaseDischarge

theorem dirac_unit_isOpenPosMeasure : (Measure.dirac ()).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨u, hu⟩ := hne
  have hmem : () ∈ U := by rwa [show u = () from rfl] at hu
  rw [Measure.dirac_apply' () hU.measurableSet, Set.indicator_of_mem hmem]
  exact one_ne_zero

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem selected_of_unique_phase_linked (S : Sector H) (y : H) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h)
    (hlink : ∃ᶠ n : ℕ in atTop,
      YMMassGap.Periods.Linked
        (YMMassGap.Periods.loss S y h (s + (n : ℝ) * h))
        (YMMassGap.Periods.loss S y h (s + ((n + 1 : ℕ) : ℝ) * h))) :
    YMMassGap.Periods.Selected S (Measure.dirac ()) () (S.center y) h := by
  refine ⟨s, fun n _ => YMMassGap.Periods.loss S (S.center y) h (s + (n : ℝ) * h),
    hs, ?_, fun _ => rfl⟩
  refine {
    integrable := fun _ => integrable_const _
    continuous := fun _ => continuous_const
    shape := fun _ => YMMassGap.Periods.loss_convex S (S.center y) hs hh.le
    observed := ?_
  }
  refine hlink.mono fun n hn => ?_
  simp only [integral_dirac]
  have h1 := loss_center_eq S y (show 0 ≤ s + (n : ℝ) * h by positivity) hh.le
  have h2 := loss_center_eq S y (show 0 ≤ s + ((n + 1 : ℕ) : ℝ) * h by positivity) hh.le
  rwa [h1, h2]

theorem selected_of_unique_phase_cubes
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (S : Sector H) (y : H) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hcubes : ∃ᶠ n : ℕ in atTop,
      Nonempty (Torus.Cubes ν
        (YMMassGap.Periods.loss S y h (s + (n : ℝ) * h))
        (YMMassGap.Periods.loss S y h (s + ((n + 1 : ℕ) : ℝ) * h)))) :
    YMMassGap.Periods.Selected S (Measure.dirac ()) () (S.center y) h :=
  selected_of_unique_phase_linked S y hs hh (hcubes.mono fun _ ⟨D⟩ => D.linked)

theorem selected_of_mixture_cubes
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure]
    (S : A → Sector H) (x : A → H) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hint : ∀ n : ℕ, Integrable (fun a => YMMassGap.Periods.loss (S a) ((S a).center (x a)) h (s + (n : ℝ) * h)) μ)
    (hcont : ∀ n : ℕ, Continuous (fun a => YMMassGap.Periods.loss (S a) ((S a).center (x a)) h (s + (n : ℝ) * h)))
    (hcubes : ∃ᶠ n : ℕ in atTop,
      Nonempty (Torus.Cubes ν
        (∫ a, YMMassGap.Periods.loss (S a) ((S a).center (x a)) h (s + (n : ℝ) * h) ∂μ)
        (∫ a, YMMassGap.Periods.loss (S a) ((S a).center (x a)) h (s + ((n + 1 : ℕ) : ℝ) * h) ∂μ)))
    (a₀ : A) :
    YMMassGap.Periods.Selected (S a₀) μ a₀ ((S a₀).center (x a₀)) h := by
  refine ⟨s, fun n a => YMMassGap.Periods.loss (S a) ((S a).center (x a)) h (s + (n : ℝ) * h),
    hs, ?_, fun _ => rfl⟩
  exact {
    integrable := hint
    continuous := hcont
    shape := fun a => YMMassGap.Periods.loss_convex (S a) ((S a).center (x a)) hs hh.le
    observed := hcubes.mono fun _ ⟨D⟩ => D.linked
  }

theorem thermal_floor_of_unique_vacuum {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {Z : ℕ → ℕ → RigidityStep.Table}
    (good : (YMMassGap.Final.thermalSteps D Z).Nonempty)
    (hlink : ∀ h ∈ YMMassGap.Final.thermalSteps D Z, ∀ y ∈ P,
      ∃ s : ℝ, 0 ≤ s ∧ ∃ᶠ n : ℕ in atTop,
        YMMassGap.Periods.Linked
          (YMMassGap.Periods.loss Q.sector y h (s + (n : ℝ) * h))
          (YMMassGap.Periods.loss Q.sector y h (s + ((n + 1 : ℕ) : ℝ) * h))) :
    0 < sInf (YMMassGap.Final.thermalSteps D Z) ∧
      ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧
        Real.log (125 / 98) / sInf (YMMassGap.Final.thermalSteps D Z) ≤ m := by
  have : (Measure.dirac ()).IsOpenPosMeasure := dirac_unit_isOpenPosMeasure
  refine YMMassGap.Final.thermal_floor Q (μ := Measure.dirac ()) (a := ()) hd good fun h hh y hy => ?_
  obtain ⟨s, hs, hl⟩ := hlink h hh y hy
  exact selected_of_unique_phase_linked Q.sector y hs hh.1 hl

theorem from_thermal_of_unique_vacuum {g : Gauge} {R : Reference g} (Q : Theory R)
    {D : ℕ → ℕ} {Z : ThermalBridge.Run} {k A : ℕ} {β : ℕ → ℕ → ℝ}
    {Φ v : ℝ → ℝ} {B C : ℝ}
    (data : ThermalBridge.Wilson.Calibrated D Z k A β Φ v B C)
    (hlink : ∀ h ∈ YMMassGap.Final.thermalSteps D Z,
      ∀ y ∈ AxisContinuum.compactStates Q.fields,
        ∃ s : ℝ, 0 ≤ s ∧ ∃ᶠ n : ℕ in atTop,
          YMMassGap.Periods.Linked
            (YMMassGap.Periods.loss Q.sector y h (s + (n : ℝ) * h))
            (YMMassGap.Periods.loss Q.sector y h (s + ((n + 1 : ℕ) : ℝ) * h))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ Real.log (125 / 98) / A ≤ m := by
  have : (Measure.dirac ()).IsOpenPosMeasure := dirac_unit_isOpenPosMeasure
  refine YMMassGap.Final.from_thermal Q (μ := Measure.dirac ()) (a := ())
    (AxisContinuum.total Q.fields) data fun h hh y hy => ?_
  obtain ⟨s, hs, hl⟩ := hlink h hh y hy
  exact selected_of_unique_phase_linked Q.sector y hs hh.1 hl

end SinglePhaseDischarge

end YMMassGap.ContinuumBridge
