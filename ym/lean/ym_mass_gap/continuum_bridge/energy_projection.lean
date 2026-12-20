module

public import ym_mass_gap.continuum_bridge.real_time
public import ym_mass_gap.continuum_bridge.laplace_dense
public import ym_mass_gap.continuum_bridge.projection_laws

/-!
# Energy projections from the scalar laws

For each state, the Gram matrix of its integer-time translates is the
Gram matrix of the Laplace monomials in the scalar energy L² space.
Approximate a Borel indicator simultaneously for each finite list of
states. This gives a single net of linear maps, so the strong limit is
linear even in a nonseparable Hilbert space.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge.Energy

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H)

private lemma energy_meas : Measurable (fun p : X => p 0) := measurable_pi_apply 0

def law (x : H) := (S.law x).map (fun p : X => p 0)

instance finite (x : H) : IsFiniteMeasure (law S x) := by
  have := S.finite x
  exact Measure.isFiniteMeasure_map _ _

theorem mass (x : H) : (law S x).real univ = ‖x‖^2 := by
  rw [← S.mass]
  simp [law, measureReal_def, Measure.map_apply energy_meas MeasurableSet.univ]

private def mono (n : ℕ) (r : ℝ) := Real.exp (-(n : ℝ) * r)

private lemma mono_mem {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hn : ∀ᵐ r ∂μ, 0 ≤ r) (n : ℕ) : MemLp (mono n) 2 μ := by
  refine MemLp.of_bound (by unfold mono; fun_prop) 1 ?_
  filter_upwards [hn] with r hr
  rw [mono, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) hr

private abbrev Pair := (H →L[ℂ] H) × ((x : H) → Lp ℝ 2 (law S x))

private def mode (n : ℕ) : Pair S :=
  (S.T n, fun x => (mono_mem (μ := law S x) (energy_marginal_nonneg S x) n).toLp _)

private def polys := Submodule.span ℝ (range (mode S))

private theorem gram_mono (x : H) (n m : ℕ) :
    inner ℂ ((mode S n).1 x) ((mode S m).1 x) =
      (inner ℝ ((mode S n).2 x) ((mode S m).2 x) : ℂ) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hm := Nat.cast_nonneg (α := ℝ) m
  have ht := add_nonneg hn hm
  have e : (inner ℂ x (S.T (n+m : ℝ) x)).im = 0 :=
    Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans (S.t_symm ht _ _))
  change inner ℂ (S.T n x) (S.T m x) = _
  rw [S.t_symm hn, ← ContinuousLinearMap.comp_apply, ← S.t_add hn hm, L2.inner_def]
  apply Complex.ext _ (e.trans (Complex.ofReal_im _).symm)
  rw [Complex.ofReal_re, S.laplace x ht]
  have h (k : ℕ) : ⇑((mode S k).2 x) =ᵐ[law S x] mono k :=
    (mono_mem (μ := law S x) (energy_marginal_nonneg S x) k).coeFn_toLp
  calc
    _ = ∫ r, mono m r * mono n r ∂law S x := by
      unfold law
      rw [integral_map energy_meas.aemeasurable (by unfold mono; fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [mono, ← Real.exp_add]
      congr 1
      ring
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [h n, h m] with r hr hs
      rw [hr, hs, Real.inner_apply, mul_comm]

private theorem gram (x : H) {a b : Pair S} (ha : a ∈ polys S) (hb : b ∈ polys S) :
    inner ℂ (a.1 x) (b.1 x) = (inner ℝ (a.2 x) (b.2 x) : ℂ) := by
  unfold polys at ha hb
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ h k =>
    obtain ⟨n,rfl⟩ := h
    obtain ⟨m,rfl⟩ := k
    exact gram_mono S x n m
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ ih jh | add_right _ _ _ _ _ _ ih jh =>
    simp [inner_add_left, inner_add_right, ih, jh]
  | smul_left r a b _ _ ih =>
    change inner ℂ (r • a.1 x) (b.1 x) = (inner ℝ (r • a.2 x) (b.2 x) : ℂ)
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, ih, real_inner_smul_left,
      Complex.ofReal_mul]
  | smul_right r a b _ _ ih =>
    change inner ℂ (a.1 x) (r • b.1 x) = (inner ℝ (a.2 x) (r • b.2 x) : ℂ)
    rw [← Complex.coe_smul, inner_smul_right, ih, real_inner_smul_right, Complex.ofReal_mul]

private theorem represent {f : ℝ → ℝ} (hf : f ∈ Submodule.span ℝ (range mono)) :
    (∀ μ : Measure ℝ, IsFiniteMeasure μ → (∀ᵐ r ∂μ, 0 ≤ r) → MemLp f 2 μ) ∧
      ∃ a ∈ polys S, ∀ x, ⇑(a.2 x) =ᵐ[law S x] f := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,rfl⟩ := h
    exact ⟨fun _ _ hn => mono_mem hn n, mode S n, Submodule.subset_span (mem_range_self n),
      fun x => (mono_mem (μ := law S x) (energy_marginal_nonneg S x) n).coeFn_toLp⟩
  | zero =>
    exact ⟨fun _ _ _ => MemLp.zero, 0, (polys S).zero_mem, fun _ => Lp.coeFn_zero _ _ _⟩
  | add f g _ _ ih jh =>
    obtain ⟨hf,a,ha,ea⟩ := ih
    obtain ⟨hg,b,hb,eb⟩ := jh
    exact ⟨fun μ h hn => (hf μ h hn).add (hg μ h hn), a+b, (polys S).add_mem ha hb,
      fun x => (Lp.coeFn_add (a.2 x) (b.2 x)).trans ((ea x).add (eb x))⟩
  | smul c f _ ih =>
    obtain ⟨hf,a,ha,ea⟩ := ih
    exact ⟨fun μ h hn => (hf μ h hn).const_smul c, c • a, (polys S).smul_mem _ ha,
      fun x => (Lp.coeFn_smul c (a.2 x)).trans ((ea x).const_smul c)⟩

private def window {A : Set ℝ} (hA : MeasurableSet A) (x : H) : Lp ℝ 2 (law S x) :=
  ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet).toLp _

private theorem window_ae {A : Set ℝ} (hA : MeasurableSet A) (x : H) :
    ⇑(window S hA x) =ᵐ[law S x] A.indicator (fun _ => (1 : ℝ)) :=
  ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet).coeFn_toLp

private theorem approx {A : Set ℝ} (hA : MeasurableSet A) (s : Finset H) {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ polys S, ∀ x ∈ s, dist (a.2 x) (window S hA x) < ε := by
  let μ := ∑ x ∈ s, law S x
  have hn : ∀ᵐ r ∂μ, 0 ≤ r :=
    ae_finsetSum_measure_iff.mpr fun x _ => energy_marginal_nonneg S x
  obtain ⟨f,hf,err⟩ := laplace_approx hn hA (pow_pos he 2)
  obtain ⟨fm,a,ha,ea⟩ := represent S hf
  refine ⟨a, ha, fun x hx => ?_⟩
  have le : law S x ≤ μ := Finset.single_le_sum (fun _ _ => bot_le) hx
  have hi := ((fm μ inferInstance hn).sub
    ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet)).integrable_sq
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt (integral_mono_measure le
    (Eventually.of_forall fun _ => sq_nonneg _) hi) err)
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (a.2 x) (window S hA x), ea x, window_ae S hA x] with r h hf hw
  simp only [h, Pi.sub_apply, hf, hw, Real.inner_apply, sq]

open scoped Classical in
private theorem net {A : Set ℝ} (hA : MeasurableSet A) :
    ∃ a : Finset H × ℕ → Pair S, (∀ i, a i ∈ polys S) ∧
      ∀ x, Tendsto (fun i => (a i).2 x) atTop (𝓝 (window S hA x)) := by
  choose a ha he using fun i : Finset H × ℕ =>
    approx S hA i.1 (show 0 < 1 / ((i.2 : ℝ) + 1) by positivity)
  refine ⟨a, ha, fun x => Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
  refine ⟨({x}, N), fun i hi => (he i x (hi.1 (Finset.mem_singleton_self x))).trans ?_⟩
  exact hN _ hi.2

private theorem norm_eq (x : H) {a : Pair S} (ha : a ∈ polys S) :
    ‖a.1 x‖ = ‖a.2 x‖ := by
  have he := gram S x ha ha
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    real_inner_self_eq_norm_sq, Complex.ofReal_inj] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private theorem window_diag {A : Set ℝ} (hA : MeasurableSet A) (x : H) :
    inner ℝ ((mode S 0).2 x) (window S hA x) = (law S x).real A ∧
    ‖window S hA x‖ ^ 2 = (law S x).real A := by
  have h : ⇑((mode S 0).2 x) =ᵐ[law S x] mono 0 :=
    (mono_mem (μ := law S x) (energy_marginal_nonneg S x) 0).coeFn_toLp
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_indicator_one (μ := law S x) hA]
  constructor <;> refine integral_congr_ae ?_ <;>
    filter_upwards [h, window_ae S hA x] with r hr hs <;>
    by_cases hmem : r ∈ A <;> simp [hr, hs, mono, hmem]

/-- The diagonal and the squared norm are both the weight of the window.
The second identity is essential for obtaining projections. -/
theorem exists_projection {A : Set ℝ} (hA : MeasurableSet A) :
    ∃ P : H →L[ℂ] H, ∀ x, ((law S x).real A : ℂ) = inner ℂ x (P x) ∧
      ‖P x‖ ^ 2 = (law S x).real A := by
  classical
  obtain ⟨a, ha, lim⟩ := net S hA
  have hc (x : H) : CauchySeq (fun i => (a i).1 x) := by
    have hc := (lim x).cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hc ⊢
    refine hc.congr fun i => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_eq S x ((polys S).sub_mem (ha i.1) (ha i.2))).symm
  choose P hP using fun x => cauchySeq_tendsto_of_complete (hc x)
  have sq (x : H) : ‖P x‖ ^ 2 = (law S x).real A := by
    have he := tendsto_nhds_unique (hP x).norm
      ((lim x).norm.congr fun i => (norm_eq S x (ha i)).symm)
    rw [he, (window_diag S hA x).2]
  let L : H →ₗ[ℂ] H :=
    { toFun := P
      map_add' := fun x y => tendsto_nhds_unique (hP (x+y))
        (((hP x).add (hP y)).congr fun _ => (map_add _ _ _).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hP (c • x))
        (((hP x).const_smul c).congr fun _ => (map_smul _ _ _).symm) }
  have hb (x : H) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖P x‖ ^ 2 ≤ _
    rw [sq, ← mass S x]
    exact measureReal_mono (subset_univ A)
  refine ⟨L.mkContinuous 1 hb, fun x => ⟨?_, sq x⟩⟩
  have h := (tendsto_const_nhds (x := (mode S 0).2 x)).inner (𝕜 := ℝ) (lim x)
  rw [(window_diag S hA x).1] at h
  refine tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp h)
    (((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (hP x)).congr fun i => ?_)
  have hg := gram S x (Submodule.subset_span (mem_range_self 0)) (ha i)
  simpa only [Function.comp_apply, mode, Nat.cast_zero, S.t_zero, ContinuousLinearMap.id_apply] using hg

open scoped Classical in
def proj (A : Set ℝ) : H →L[ℂ] H :=
  if h : MeasurableSet A then (exists_projection S h).choose else 0

theorem diag {A : Set ℝ} (h : MeasurableSet A) (x : H) :
    ((law S x).real A : ℂ) = inner ℂ x (proj S A x) := by
  rw [proj, dite_eq_left h]
  exact ((exists_projection S h).choose_spec x).1

theorem sq_norm {A : Set ℝ} (h : MeasurableSet A) (x : H) :
    ‖proj S A x‖ ^ 2 = (law S x).real A := by
  rw [proj, dite_eq_left h]
  exact ((exists_projection S h).choose_spec x).2

/-- The scalar energy laws determine the orthogonal spectral projections. -/
def hamiltonian : HamiltonianPVM H where
  proj := proj S
  law := law S
  finite := finite S
  nonneg_spec := energy_marginal_nonneg S
  proj_inter := projection_inter _ _ (finite S) (diag S) (sq_norm S)
  proj_selfAdjoint := projection_symm _ _ (diag S)
  diag_identity := diag S
  Ω := S.Ω
  unit := S.unit
  vac_kernel x := by
    rw [law, measureReal_def, Measure.map_apply energy_meas (measurableSet_singleton _)]
    exact S.atom x

theorem normalized : proj S univ = ContinuousLinearMap.id ℂ H := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun x => ?_)
  change inner ℂ (proj S univ x) x = inner ℂ x x
  rw [← inner_conj_symm, ← diag S MeasurableSet.univ, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, mass S x]

theorem gap_iff {δ : ℝ} (hd : 0 < δ) :
    S.OpenGap δ ↔ proj S (Ioo 0 δ) = 0 := by
  rw [show proj S = (hamiltonian S).proj from rfl,
    (hamiltonian S).proj_eq_zero_iff_forall measurableSet_Ioo]
  simp only [Sector.OpenGap, hd, true_and, hamiltonian, law, Measure.map_apply
    energy_meas measurableSet_Ioo]
  rfl

end YMMassGap.ContinuumBridge.Energy
