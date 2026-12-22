module

public import MassGap.Shared.Target
public import MassGap.AxisContinuum.Density
public import MassGap.AxisContinuum.Vacuum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge

lemma integrable_exp_neg_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun E : ℝ => Real.exp (-u * E)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (show Continuous (fun E : ℝ => Real.exp (-u * E)) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [hμ] with E hE
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hE

lemma integrable_exp_neg_nat_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (n : ℕ) :
    Integrable (fun E : ℝ => ((Real.exp (-E) : ℝ) : ℂ) ^ n) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (show Continuous (fun E : ℝ => ((Real.exp (-E) : ℝ) : ℂ) ^ n) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [hμ] with E hE
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE))

lemma charFun_exp_neg_tendsto {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (t : ℝ) :
    Tendsto
      (fun N : ℕ =>
        ∑ m ∈ Finset.range N,
          ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) *
            ((∫ E, Real.exp (-(m : ℝ) * E) ∂μ : ℝ) : ℂ))
      atTop
      (𝓝 (charFun (μ.map (fun E : ℝ => Real.exp (-E))) t)) := by
  have hphi_meas : Measurable (fun E : ℝ => Real.exp (-E)) :=
    (show Continuous (fun E : ℝ => Real.exp (-E)) by fun_prop).measurable
  have hchar_int :
      charFun (μ.map (fun E : ℝ => Real.exp (-E))) t =
        ∫ E, Complex.exp (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ∂μ := by
    rw [charFun_apply_real, integral_map hphi_meas.aemeasurable
      (show Continuous (fun y : ℝ => Complex.exp (↑t * ↑y * Complex.I)) by fun_prop).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    dsimp only
    congr 1
    ring
  rw [hchar_int]
  have hterm_int (m : ℕ) :
      Integrable (fun E : ℝ =>
        (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ^ m / (m.factorial : ℂ)) μ := by
    have hi := integrable_exp_neg_nat_mul hμ m
    refine (hi.const_mul (((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))).congr
      (Eventually.of_forall fun E => ?_)
    dsimp only
    rw [mul_pow]
    ring
  have hterm (m : ℕ) :
      ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) *
          ((∫ E, Real.exp (-(m : ℝ) * E) ∂μ : ℝ) : ℂ) =
        ∫ E, (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ^ m / (m.factorial : ℂ) ∂μ := by
    have hre : (∫ E, Real.exp (-(m : ℝ) * E) ∂μ) = ∫ E, (Real.exp (-E)) ^ m ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      dsimp only
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hre]
    have hreal_int : Integrable (fun E : ℝ => (Real.exp (-E)) ^ m) μ := by
      have hi := integrable_exp_neg_mul hμ (Nat.cast_nonneg m)
      refine hi.congr (Eventually.of_forall fun E => ?_)
      dsimp only
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    have hcomm :
        ((∫ E, (Real.exp (-E)) ^ m ∂μ : ℝ) : ℂ) =
          ∫ E, (((Real.exp (-E)) ^ m : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hreal_int).symm
    rw [hcomm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    dsimp only
    rw [Complex.ofReal_pow, mul_pow]
    ring
  have hpart_int (N : ℕ) :
      Integrable (fun E : ℝ => ∑ m ∈ Finset.range N,
        (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ^ m / (m.factorial : ℂ)) μ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hadd := ih.add (hterm_int N)
      refine hadd.congr (Eventually.of_forall fun E => ?_)
      simp [Finset.sum_range_succ]
  have hsum_int (N : ℕ) :
      (∑ m ∈ Finset.range N,
          ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) *
            ((∫ E, Real.exp (-(m : ℝ) * E) ∂μ : ℝ) : ℂ)) =
        ∫ E, ∑ m ∈ Finset.range N,
          (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ^ m / (m.factorial : ℂ) ∂μ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hterm N, ← integral_add (hpart_int N) (hterm_int N)]
      refine integral_congr_ae (Eventually.of_forall fun E => ?_)
      simp [Finset.sum_range_succ]
  have hmain_int :
      Integrable (fun E : ℝ => Complex.exp (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (show Continuous (fun E : ℝ => Complex.exp (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ))) by
        fun_prop).aestronglyMeasurable ?_
    refine Eventually.of_forall fun E => ?_
    have heq : ((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ) =
        ((t * Real.exp (-E) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have htail : Tendsto (fun N : ℕ => (|t| ^ N / (N.factorial : ℝ) * 2) * μ.real univ)
      atTop (𝓝 0) := by
    have hs := (Real.summable_pow_div_factorial |t|).tendsto_atTop_zero
    simpa [zero_mul] using (hs.mul_const (2 : ℝ)).mul_const (μ.real univ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun N : ℕ => (|t| ^ N / (N.factorial : ℝ) * 2) * μ.real univ)
    ?_ htail
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |t|)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [Real.norm_of_nonneg (norm_nonneg _), hsum_int N, norm_sub_rev]
  rw [← integral_sub hmain_int (hpart_int N)]
  have hpoint :
      ∀ᵐ E ∂μ,
        ‖Complex.exp (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) -
            ∑ m ∈ Finset.range N,
              (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ^ m / (m.factorial : ℂ)‖ ≤
          |t| ^ N / (N.factorial : ℝ) * 2 := by
    filter_upwards [hμ] with E hE
    set z : ℂ := ((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)
    have hz_norm : ‖z‖ ≤ |t| := by
      simp only [z, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos (-E))]
      calc |t| * Real.exp (-E) ≤ |t| * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE)) (abs_nonneg t)
        _ = |t| := mul_one _
    have hdiv : ‖z‖ / (N.succ : ℝ) ≤ 1 / 2 := by
      have hNpos : (0 : ℝ) < (N.succ : ℝ) := by positivity
      have hNle : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      rw [div_le_iff₀ hNpos]
      have : 2 * |t| < (N.succ : ℝ) := by
        rw [Nat.cast_succ]
        linarith
      linarith
    have hb := Complex.exp_bound' (x := z) (n := N) hdiv
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_norm N) (by positivity))
      (by norm_num)
  calc
    ‖∫ E, (Complex.exp (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) -
        ∑ m ∈ Finset.range N,
          (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ^ m / (m.factorial : ℂ)) ∂μ‖
      ≤ ∫ E, ‖Complex.exp (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) -
          ∑ m ∈ Finset.range N,
            (((t : ℂ) * Complex.I) * (Real.exp (-E) : ℂ)) ^ m / (m.factorial : ℂ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _E, (|t| ^ N / (N.factorial : ℝ) * 2) ∂μ :=
        integral_mono_ae (hmain_int.sub (hpart_int N)).norm (integrable_const _) hpoint
    _ = (|t| ^ N / (N.factorial : ℝ) * 2) * μ.real univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

theorem measure_ext_of_laplace_nat {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (hν : ∀ᵐ E ∂ν, 0 ≤ E)
    (heq : ∀ n : ℕ, (∫ E, Real.exp (-(n : ℝ) * E) ∂μ) = ∫ E, Real.exp (-(n : ℝ) * E) ∂ν) :
    μ = ν := by
  let φ : ℝ → ℝ := fun E => Real.exp (-E)
  let ψ : ℝ → ℝ := fun y => -Real.log y
  have hφ : Measurable φ := (show Continuous φ by unfold φ; fun_prop).measurable
  have hψ : Measurable ψ := Real.measurable_log.neg
  have hmap : μ.map φ = ν.map φ := by
    apply Measure.ext_of_charFun
    funext t
    have h1 := charFun_exp_neg_tendsto hμ t
    have h2 := charFun_exp_neg_tendsto hν t
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hleft : ψ ∘ φ = id := by
    funext E
    simp [ψ, φ]
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (ψ ∘ φ) := by rw [hleft]
    _ = (μ.map φ).map ψ := (Measure.map_map hψ hφ).symm
    _ = (ν.map φ).map ψ := by rw [hmap]
    _ = ν.map (ψ ∘ φ) := Measure.map_map hψ hφ
    _ = ν.map id := by rw [hleft]
    _ = ν := Measure.map_id

theorem measure_ext_of_laplace {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (hν : ∀ᵐ E ∂ν, 0 ≤ E)
    (heq : ∀ u : ℝ, 0 ≤ u → (∫ E, Real.exp (-u * E) ∂μ) = ∫ E, Real.exp (-u * E) ∂ν) :
    μ = ν :=
  measure_ext_of_laplace_nat hμ hν fun n => heq n (Nat.cast_nonneg n)

theorem fourier_eq_of_laplace_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) (hν : ∀ᵐ E ∂ν, 0 ≤ E)
    (heq : ∀ u : ℝ, 0 ≤ u → (∫ E, Real.exp (-u * E) ∂μ) = ∫ E, Real.exp (-u * E) ∂ν) (t : ℝ) :
    (∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂μ) =
      ∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂ν := by
  rw [measure_ext_of_laplace hμ hν heq]

theorem tendsto_laplace_atTop_atom_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ E ∂μ, 0 ≤ E) :
    Tendsto (fun u : ℝ => ∫ E, Real.exp (-u * E) ∂μ) atTop (𝓝 (μ.real {0})) := by
  have hind : (∫ E, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) E ∂μ) = μ.real {0} :=
    integral_indicator_one (measurableSet_singleton (0 : ℝ))
  rw [← hind]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (integrable_exp_neg_mul hμ hu).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    filter_upwards [hμ] with E hE
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hE
  · filter_upwards [hμ] with E hE
    rcases hE.eq_or_lt with rfl | hpos
    · simp only [mul_zero, Real.exp_zero, Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
        Pi.one_apply]
      exact tendsto_const_nhds
    · have hne : E ∉ ({0} : Set ℝ) := by simp [hpos.ne']
      rw [Set.indicator_of_notMem hne]
      have hlin : Tendsto (fun u : ℝ => -u * E) atTop atBot := by
        have h := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
        refine h.congr fun u => ?_
        dsimp only [id_eq]
        ring
      exact Real.tendsto_exp_atBot.comp hlin

structure PreHamiltonianPVM (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] where
  proj : Set ℝ → ℋ →L[ℂ] ℋ
  law : ℋ → Measure ℝ
  finite : ∀ x, IsFiniteMeasure (law x)
  nonneg_spec : ∀ x, ∀ᵐ E ∂law x, 0 ≤ E
  proj_inter : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
    (proj A).comp (proj B) = proj (A ∩ B)
  proj_selfAdjoint : ∀ {A : Set ℝ}, MeasurableSet A →
    ContinuousLinearMap.adjoint (proj A) = proj A
  diag_identity : ∀ {A : Set ℝ}, MeasurableSet A → ∀ x : ℋ,
    ((law x).real A : ℂ) = inner ℂ x (proj A x)

structure HamiltonianPVM (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] extends PreHamiltonianPVM ℋ where
  Ω : ℋ
  unit : ‖Ω‖ = 1
  vac_kernel : ∀ x : ℋ, (law x).real {0} = ‖inner ℂ Ω x‖ ^ 2

namespace PreHamiltonianPVM

variable {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  (P : PreHamiltonianPVM ℋ)

def SpecSubset (S : Set ℝ) : Prop :=
  P.proj Sᶜ = 0

def HasSpecGap (Δ : ℝ) : Prop :=
  P.SpecSubset ({0} ∪ Ici Δ)

theorem kills {A : Set ℝ} (hA : MeasurableSet A) (u : ℋ) (h : P.law u A = 0) :
    P.proj A u = 0 := by
  have he : (P.proj A).comp (P.proj A) = P.proj A := by
    rw [P.proj_inter hA hA, inter_self]
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [← ContinuousLinearMap.adjoint_inner_right, P.proj_selfAdjoint hA,
    ← ContinuousLinearMap.comp_apply, he, ← P.diag_identity hA, measureReal_def, h]
  simp

theorem proj_eq_zero_iff_forall {A : Set ℝ} (hA : MeasurableSet A) :
    P.proj A = 0 ↔ ∀ u : ℋ, P.law u A = 0 := by
  constructor
  · intro he u
    have := P.finite u
    have hd := P.diag_identity hA u
    rw [he] at hd
    change ((P.law u).real A : ℂ) = inner ℂ u (0 : ℋ) at hd
    rw [inner_zero_right, Complex.ofReal_eq_zero] at hd
    exact (measureReal_eq_zero_iff (by finiteness)).mp hd
  · intro h
    exact ContinuousLinearMap.ext fun u => P.kills hA u (h u)

theorem proj_zero_on_total {A : Set ℝ} (hA : MeasurableSet A) {S : Set ℋ}
    (hS : Dense (Submodule.span ℂ S : Set ℋ)) :
    P.proj A = 0 ↔ ∀ u ∈ S, P.law u A = 0 := by
  constructor
  · intro he u _
    exact (P.proj_eq_zero_iff_forall hA).mp he u
  · intro h
    have hsub : Submodule.span ℂ S ≤ LinearMap.ker (P.proj A).toLinearMap :=
      Submodule.span_le.mpr fun u hu => P.kills hA u (h u hu)
    exact ContinuousLinearMap.ext fun x => closure_minimal
      (s := (Submodule.span ℂ S : Set ℋ)) (fun _ hx => hsub hx)
      (P.proj A).isClosed_ker (hS x)

theorem hasSpecGap_iff_proj_Ioo {Δ : ℝ} (hΔ : 0 < Δ) :
    P.HasSpecGap Δ ↔ P.proj (Ioo 0 Δ) = 0 := by
  have hcomp_eq : ({0} ∪ Ici Δ : Set ℝ)ᶜ = Iio 0 ∪ Ioo 0 Δ := by
    ext E
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, mem_Ici, not_or, not_le,
      mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨hne, hlt⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hlt⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨h.ne, h.trans hΔ⟩
      · exact ⟨h1.ne', h2⟩
  have hmeas_c : MeasurableSet (({0} ∪ Ici Δ : Set ℝ)ᶜ) :=
    ((measurableSet_singleton (0 : ℝ)).union measurableSet_Ici).compl
  rw [HasSpecGap, SpecSubset, P.proj_eq_zero_iff_forall hmeas_c,
    P.proj_eq_zero_iff_forall measurableSet_Ioo]
  constructor
  · intro h u
    exact measure_mono_null (by rw [hcomp_eq]; exact subset_union_right) (h u)
  · intro h u
    rw [hcomp_eq]
    have hneg : P.law u (Iio 0) = 0 := by
      have hae := ae_iff.mp (P.nonneg_spec u)
      refine measure_mono_null (fun E (hE : E < 0) => ?_) hae
      exact not_le.mpr hE
    exact measure_union_null hneg (h u)

def realBand (Δ : ℝ) (k : ℕ) : Set ℝ :=
  Icc ((k + 1 : ℝ)⁻¹) (Δ - (k + 1 : ℝ)⁻¹)

theorem realBand_cover (Δ : ℝ) : Ioo 0 Δ = ⋃ k : ℕ, realBand Δ k := by
  ext E
  simp only [realBand, mem_Ioo, mem_iUnion, mem_Icc]
  constructor
  · intro ⟨hl, hu⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hl (sub_pos.mpr hu))
    rw [one_div] at hk
    exact ⟨k, (lt_min_iff.mp hk).1.le, by linarith [(lt_min_iff.mp hk).2]⟩
  · rintro ⟨k, hl, hu⟩
    have h : 0 < (k + 1 : ℝ)⁻¹ := by positivity
    exact ⟨lt_of_lt_of_le h hl, by linarith⟩

end PreHamiltonianPVM

section Bridge

variable {H ℋ : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

lemma energy_marginal_nonneg (S : Sector H) (x : H) :
    ∀ᵐ E ∂((S.law x).map (fun p : X => p 0)), 0 ≤ E := by
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  rw [ae_map_iff hmeas.aemeasurable measurableSet_Ici]
  filter_upwards [S.cone x] with p hp using hp.1

theorem energy_law_eq_of_euclidean (S : Sector H) (P : PreHamiltonianPVM ℋ)
    {x : H} {y : ℋ}
    (he : ∀ u : ℝ, 0 ≤ u →
      (inner ℂ x (S.T u x)).re = ∫ E, Real.exp (-u * E) ∂P.law y) :
    (S.law x).map (fun p : X => p 0) = P.law y := by
  have := S.finite x
  have := P.finite y
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  have : IsFiniteMeasure ((S.law x).map (fun p : X => p 0)) :=
    Measure.isFiniteMeasure_map (S.law x) (fun p : X => p 0)
  refine measure_ext_of_laplace (energy_marginal_nonneg S x) (P.nonneg_spec y) fun u hu => ?_
  rw [integral_map hmeas.aemeasurable
    (show Continuous (fun E : ℝ => Real.exp (-u * E)) by fun_prop).aestronglyMeasurable, ← he u hu,
    S.laplace x hu]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  congr 1
  ring

theorem minkowski_match_of_euclidean (S : Sector H) (P : PreHamiltonianPVM ℋ)
    {x : H} {y : ℋ}
    (he : ∀ u : ℝ, 0 ≤ u →
      (inner ℂ x (S.T u x)).re = ∫ E, Real.exp (-u * E) ∂P.law y) (t : ℝ) :
    inner ℂ x (S.U (YMMassGap.AxisContinuum.time t) x) =
      ∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂P.law y := by
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  rw [← energy_law_eq_of_euclidean S P he,
    integral_map hmeas.aemeasurable
      (show Continuous (fun E : ℝ => Complex.exp (Complex.I * ((t * E : ℝ) : ℂ))) by
        fun_prop).aestronglyMeasurable,
    S.fourier]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [YMMassGap.AxisContinuum.mink_time, mul_comm (p 0) t]

theorem energy_law_eq_of_minkowski (S : Sector H) (P : PreHamiltonianPVM ℋ)
    {x : H} {y : ℋ}
    (he : ∀ t : ℝ,
      inner ℂ x (S.U (YMMassGap.AxisContinuum.time t) x) =
        ∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂P.law y) :
    (S.law x).map (fun p : X => p 0) = P.law y := by
  have := S.finite x
  have := P.finite y
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  have : IsFiniteMeasure ((S.law x).map (fun p : X => p 0)) :=
    Measure.isFiniteMeasure_map (S.law x) (fun p : X => p 0)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hmeas.aemeasurable
      (show Continuous (fun r : ℝ => Complex.exp (↑t * ↑r * Complex.I)) by fun_prop).aestronglyMeasurable]
  have hh := he t
  rw [S.fourier] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [YMMassGap.AxisContinuum.mink_time, Complex.ofReal_mul]
    congr 1
    ring
  · refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    dsimp only
    rw [Complex.ofReal_mul]
    congr 1
    ring

theorem openGap_iff_hasSpecGap_of_energy_laws (S : Sector H) (P : PreHamiltonianPVM ℋ)
    {ι : Type*} (x : ι → H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (hlaw : ∀ i, (S.law (x i)).map (fun p : X => p 0) = P.law (y i)) (Δ : ℝ) :
    S.OpenGap Δ ↔ 0 < Δ ∧ P.HasSpecGap Δ := by
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  have hb (i : ι) :
      S.law (x i) {p : X | 0 < p 0 ∧ p 0 < Δ} = P.law (y i) (Ioo 0 Δ) := by
    have e := congrArg (fun μ : Measure ℝ => μ (Ioo 0 Δ)) (hlaw i)
    rw [Measure.map_apply hmeas measurableSet_Ioo] at e
    exact e
  constructor
  · intro hg
    refine ⟨hg.1, (P.hasSpecGap_iff_proj_Ioo hg.1).mpr ?_⟩
    rw [P.proj_zero_on_total measurableSet_Ioo hy]
    rintro _ ⟨i, rfl⟩
    exact (hb i).symm.trans (hg.2 (x i))
  · rintro ⟨hΔ, hspec⟩
    have hproj : P.proj (Ioo 0 Δ) = 0 := (P.hasSpecGap_iff_proj_Ioo hΔ).mp hspec
    have hzero := (P.proj_zero_on_total measurableSet_Ioo hy).mp hproj
    refine (S.openGap_iff_bands hx).mpr ⟨hΔ, ?_⟩
    rintro _ ⟨i, rfl⟩ k
    refine measure_mono_null ?_ ((hb i).trans (hzero _ ⟨i, rfl⟩))
    rw [energyBand_cover]
    exact subset_iUnion (energyBand Δ) k

theorem openGap_iff_hasSpecGap_of_euclidean (S : Sector H) (P : PreHamiltonianPVM ℋ)
    {ι : Type*} (x : ι → H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ i, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (x i) (S.T u (x i))).re = ∫ E, Real.exp (-u * E) ∂P.law (y i)) (Δ : ℝ) :
    S.OpenGap Δ ↔ 0 < Δ ∧ P.HasSpecGap Δ :=
  openGap_iff_hasSpecGap_of_energy_laws S P x y hx hy
    (fun i => energy_law_eq_of_euclidean S P (he i)) Δ

theorem openGap_iff_hasSpecGap_of_minkowski (S : Sector H) (P : PreHamiltonianPVM ℋ)
    {ι : Type*} (x : ι → H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ i t,
      inner ℂ (x i) (S.U (YMMassGap.AxisContinuum.time t) (x i)) =
        ∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂P.law (y i)) (Δ : ℝ) :
    S.OpenGap Δ ↔ 0 < Δ ∧ P.HasSpecGap Δ :=
  openGap_iff_hasSpecGap_of_energy_laws S P x y hx hy
    (fun i => energy_law_eq_of_minkowski S P (he i)) Δ

theorem atMass_iff_hamiltonian_spec_of_euclidean {g : Gauge} {R : Reference g} (Q : Theory R)
    (P : PreHamiltonianPVM ℋ) {ι : Type*} (x : ι → Q.H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set Q.H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ i, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (x i) (Q.sector.T u (x i))).re = ∫ E, Real.exp (-u * E) ∂P.law (y i))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P.HasSpecGap Δ ↔ ∃ m : ℝ, Δ ≤ m ∧ YMMassGap.Final.AtMass Q m := by
  constructor
  · intro hspec
    have hopen : Q.sector.OpenGap Δ :=
      (openGap_iff_hasSpecGap_of_euclidean Q.sector P x y hx hy he Δ).mpr ⟨hΔ, hspec⟩
    obtain ⟨m, hm, hle⟩ := YMMassGap.Final.lower_bound Q hopen
    exact ⟨m, hle, hm⟩
  · rintro ⟨m, hle, hm⟩
    have hopen : Q.sector.OpenGap Δ := by
      refine ⟨hΔ, fun v => measure_mono_null ?_ (hm.2.1 v)⟩
      intro p hp
      exact ⟨hp.1, lt_of_lt_of_le hp.2 hle⟩
    exact ((openGap_iff_hasSpecGap_of_euclidean Q.sector P x y hx hy he Δ).mp hopen).2

theorem atMass_iff_hamiltonian_lub_of_euclidean {g : Gauge} {R : Reference g} (Q : Theory R)
    (P : PreHamiltonianPVM ℋ) {ι : Type*} (x : ι → Q.H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set Q.H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ i, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (x i) (Q.sector.T u (x i))).re = ∫ E, Real.exp (-u * E) ∂P.law (y i))
    (m : ℝ) :
    YMMassGap.Final.AtMass Q m ↔
      0 < m ∧ IsLUB {d : ℝ | 0 < d ∧ P.HasSpecGap d} m := by
  rw [YMMassGap.Final.sharp_iff,
    show {d : ℝ | Q.sector.OpenGap d} = {d : ℝ | 0 < d ∧ P.HasSpecGap d} from
      Set.ext fun d => openGap_iff_hasSpecGap_of_euclidean Q.sector P x y hx hy he d]

theorem atMass_iff_hamiltonian_spec_of_minkowski {g : Gauge} {R : Reference g} (Q : Theory R)
    (P : PreHamiltonianPVM ℋ) {ι : Type*} (x : ι → Q.H) (y : ι → ℋ)
    (hx : Dense (Submodule.span ℂ (range x) : Set Q.H))
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ i t,
      inner ℂ (x i) (Q.sector.U (YMMassGap.AxisContinuum.time t) (x i)) =
        ∫ E, Complex.exp (Complex.I * ((t * E : ℝ) : ℂ)) ∂P.law (y i))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P.HasSpecGap Δ ↔ ∃ m : ℝ, Δ ≤ m ∧ YMMassGap.Final.AtMass Q m := by
  constructor
  · intro hspec
    have hopen : Q.sector.OpenGap Δ :=
      (openGap_iff_hasSpecGap_of_minkowski Q.sector P x y hx hy he Δ).mpr ⟨hΔ, hspec⟩
    obtain ⟨m, hm, hle⟩ := YMMassGap.Final.lower_bound Q hopen
    exact ⟨m, hle, hm⟩
  · rintro ⟨m, hle, hm⟩
    have hopen : Q.sector.OpenGap Δ := by
      refine ⟨hΔ, fun v => measure_mono_null ?_ (hm.2.1 v)⟩
      intro p hp
      exact ⟨hp.1, lt_of_lt_of_le hp.2 hle⟩
    exact ((openGap_iff_hasSpecGap_of_minkowski Q.sector P x y hx hy he Δ).mp hopen).2

theorem atMass_iff_hamiltonian_spec_of_compact_words {g : Gauge} {R : Reference g} (Q : Theory R)
    (P : PreHamiltonianPVM ℋ)
    (y : AxisContinuum.compactStates Q.fields → ℋ)
    (hy : Dense (Submodule.span ℂ (range y) : Set ℋ))
    (he : ∀ w : AxisContinuum.compactStates Q.fields, ∀ u : ℝ, 0 ≤ u →
      (inner ℂ (w : Q.H) (Q.sector.T u (w : Q.H))).re = ∫ E, Real.exp (-u * E) ∂P.law (y w))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P.HasSpecGap Δ ↔ ∃ m : ℝ, Δ ≤ m ∧ YMMassGap.Final.AtMass Q m := by
  have hx : Dense (Submodule.span ℂ (range (Subtype.val :
      AxisContinuum.compactStates Q.fields → Q.H)) : Set Q.H) := by
    rw [Subtype.range_coe_subtype]
    exact AxisContinuum.total Q.fields
  exact atMass_iff_hamiltonian_spec_of_euclidean Q P Subtype.val y hx hy he hΔ

end Bridge

end YMMassGap.ContinuumBridge
