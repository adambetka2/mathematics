module

public import Gromov.Quantum.Interactions.Decay
public import Gromov.Quantum.Interactions.Strip
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace
namespace Gromov.Quantum.Interactions

abbrev Stripμ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

abbrev StripH := Lp ℝ 2 Stripμ

private theorem int_add' {μ : Measure ℝ} {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private theorem int_const_mul' {μ : Measure ℝ} {f : ℝ → ℝ} (c : ℝ) (hf : Integrable f μ) :
    Integrable (fun x => c * f x) μ := hf.const_mul c

private theorem integral_Ioi_shift (u : ℝ) (f : ℝ → ℝ) :
    (∫ v in Set.Ioi u, f v) = ∫ t in Set.Ioi (0 : ℝ), f (t + u) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ u,
    ← integral_indicator measurableSet_Ioi]
  congr 1; funext t
  by_cases h : 0 < t
  · have h1 : t + u ∈ Set.Ioi u := by simp [h]
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
  · have h1 : t + u ∉ Set.Ioi u := by simp [h]
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from h)]

private theorem integrableOn_Ioi_shift (u : ℝ) (f : ℝ → ℝ) :
    IntegrableOn f (Set.Ioi u) volume ↔ IntegrableOn (fun t => f (t + u)) (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) u).integrable_comp_emb
    (measurableEmbedding_addRight u) (g := (Set.Ioi u).indicator f)
  rw [← hmp]
  have heq : ((Set.Ioi u).indicator f ∘ (· + u)) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => f (t + u)) := by
    funext t
    dsimp only [Function.comp_apply]
    by_cases h : 0 < t
    · have h1 : t + u ∈ Set.Ioi u := by simp [h]
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
    · have h1 : t + u ∉ Set.Ioi u := by simp [h]
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from h)]
  rw [heq]

private theorem tendsto_pow_mul_exp_neg {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-α * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    simpa only [neg_mul] using this
  have h2 := h1.comp (tendsto_id.const_mul_atTop hα)
  have h3 := h2.const_mul (α⁻¹ ^ k)
  rw [mul_zero] at h3
  refine h3.congr fun x => ?_
  dsimp only [Function.comp_apply, id_eq]
  have hpow : α⁻¹ ^ k * (α * x) ^ k = x ^ k := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, one_mul]
  rw [← mul_assoc, hpow, neg_mul]

private theorem int_Ioi_exp_from {u α : ℝ} (hα : 0 < α) :
    (∫ x in Set.Ioi u, Real.exp (-α * x)) = Real.exp (-α * u) / α ∧
    IntegrableOn (fun x => Real.exp (-α * x)) (Set.Ioi u) volume := by
  let F : ℝ → ℝ := fun x => -(Real.exp (-α * x) / α)
  have hderiv : ∀ x ∈ Set.Ici u, HasDerivAt F (Real.exp (-α * x)) x := fun x _ => by
    have h1 := ((hasDerivAt_id' x).const_mul (-α)).exp
    convert (h1.div_const α).neg using 1
    field_simp [hα.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg hα 0).div_const α).neg
    simpa only [pow_zero, one_mul, zero_div, neg_zero] using h
  have hnn : ∀ x ∈ Set.Ioi u, 0 ≤ Real.exp (-α * x) := fun x _ => (Real.exp_pos _).le
  have hint : IntegrableOn (fun x => Real.exp (-α * x)) (Set.Ioi u) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [F, zero_sub, neg_neg] at heq
  exact ⟨heq, hint⟩

private theorem int_Ioi_sub_mul_exp_from {u α : ℝ} (hα : 0 < α) :
    (∫ x in Set.Ioi u, (x - u) * Real.exp (-α * x)) = Real.exp (-α * u) / α ^ 2 ∧
    IntegrableOn (fun x => (x - u) * Real.exp (-α * x)) (Set.Ioi u) volume := by
  let F : ℝ → ℝ := fun x => -((α * (x - u) + 1) / α ^ 2 * Real.exp (-α * x))
  have hderiv : ∀ x ∈ Set.Ici u, HasDerivAt F ((x - u) * Real.exp (-α * x)) x := fun x _ => by
    have hlin : HasDerivAt (fun t => (α * (t - u) + 1) / α ^ 2) (α / α ^ 2) x := by
      convert ((((hasDerivAt_id' x).sub_const u).const_mul α).add_const 1).div_const (α ^ 2) using 1
      ring
    have hexp := ((hasDerivAt_id' x).const_mul (-α)).exp
    convert (hlin.fun_mul hexp).neg using 1
    field_simp [hα.ne']
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg hα 1).const_mul (α / α ^ 2)
    have h0 := (tendsto_pow_mul_exp_neg hα 0).const_mul ((1 - α * u) / α ^ 2)
    have hadd := (h1.add h0).neg
    simp only [mul_zero, add_zero, neg_zero] at hadd
    refine hadd.congr fun x => ?_
    simp only [F, pow_one, pow_zero, one_mul]
    field_simp [hα.ne']
    ring
  have hnn : ∀ x ∈ Set.Ioi u, 0 ≤ (x - u) * Real.exp (-α * x) := fun x hx =>
    mul_nonneg (sub_nonneg.mpr (Set.mem_Ioi.mp hx).le) (Real.exp_pos _).le
  have hint : IntegrableOn (fun x => (x - u) * Real.exp (-α * x)) (Set.Ioi u) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [F, sub_self, mul_zero, zero_add, zero_sub, neg_neg, one_div, inv_mul_eq_div] at heq
  exact ⟨heq, hint⟩

private theorem int_Ioi_sq_exp {α : ℝ} (hα : 0 < α) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-α * x)) = 2 / α ^ 3 ∧
    IntegrableOn (fun x => x ^ 2 * Real.exp (-α * x)) (Set.Ioi (0 : ℝ)) volume := by
  let F : ℝ → ℝ := fun x => -((α ^ 2 * x ^ 2 + 2 * α * x + 2) / α ^ 3 * Real.exp (-α * x))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (x ^ 2 * Real.exp (-α * x)) x := fun x _ => by
    have hp : HasDerivAt (fun t => (α ^ 2 * t ^ 2 + 2 * α * t + 2) / α ^ 3)
        ((2 * α ^ 2 * x + 2 * α) / α ^ 3) x := by
      have h1 : HasDerivAt (fun t => α ^ 2 * t ^ 2) (α ^ 2 * (2 * x ^ 1 * 1)) x :=
        ((hasDerivAt_id' x).fun_pow 2).const_mul (α ^ 2)
      have h2 : HasDerivAt (fun t => 2 * α * t) (2 * α * 1) x :=
        (hasDerivAt_id' x).const_mul (2 * α)
      convert ((h1.fun_add h2).add_const 2).div_const (α ^ 3) using 1
      ring
    have hexp := ((hasDerivAt_id' x).const_mul (-α)).exp
    convert (hp.fun_mul hexp).neg using 1
    field_simp [hα.ne']
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h2 := (tendsto_pow_mul_exp_neg hα 2).const_mul (α ^ 2 / α ^ 3)
    have h1 := (tendsto_pow_mul_exp_neg hα 1).const_mul (2 * α / α ^ 3)
    have h0 := (tendsto_pow_mul_exp_neg hα 0).const_mul (2 / α ^ 3)
    have hadd := ((h2.add h1).add h0).neg
    simp only [mul_zero, add_zero, neg_zero] at hadd
    refine hadd.congr fun x => ?_
    simp only [F, pow_one, pow_zero, one_mul]
    field_simp [hα.ne']
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x ^ 2 * Real.exp (-α * x) := fun x _ => by positivity
  have hint : IntegrableOn (fun x => x ^ 2 * Real.exp (-α * x)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [F, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, Real.exp_zero,
    mul_one, zero_sub, neg_neg] at heq
  exact ⟨heq, hint⟩

private theorem int_Ioi_exp {α : ℝ} (hα : 0 < α) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x)) = 1 / α ∧
    IntegrableOn (fun x => Real.exp (-α * x)) (Set.Ioi (0 : ℝ)) volume := by
  simpa only [mul_zero, Real.exp_zero] using int_Ioi_exp_from (u := 0) hα

private theorem int_Ioi_mul_exp {α : ℝ} (hα : 0 < α) :
    (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-α * x)) = 1 / α ^ 2 ∧
    IntegrableOn (fun x => x * Real.exp (-α * x)) (Set.Ioi (0 : ℝ)) volume := by
  simpa only [sub_zero, mul_zero, Real.exp_zero] using int_Ioi_sub_mul_exp_from (u := 0) hα

private theorem int_Ioc_exp {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    (∫ x in Set.Ioc 0 u, Real.exp (-α * x)) = (1 - Real.exp (-α * u)) / α := by
  rw [← intervalIntegral.integral_of_le hu]
  let F : ℝ → ℝ := fun x => -(Real.exp (-α * x) / α)
  have hderiv : ∀ x ∈ Set.uIcc 0 u, HasDerivAt F (Real.exp (-α * x)) x := fun x _ => by
    have h1 := ((hasDerivAt_id' x).const_mul (-α)).exp
    convert (h1.div_const α).neg using 1
    field_simp [hα.ne']
  have hint : IntervalIntegrable (fun x => Real.exp (-α * x)) volume 0 u :=
    (by fun_prop : Continuous fun x => Real.exp (-α * x)).intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.exp_zero]
  ring

private theorem int_Ioc_sub_mul_exp {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    (∫ x in Set.Ioc 0 u, (u - x) * Real.exp (-α * x)) =
      u / α - (1 - Real.exp (-α * u)) / α ^ 2 := by
  rw [← intervalIntegral.integral_of_le hu]
  let F : ℝ → ℝ := fun x => -((α * (u - x) - 1) / α ^ 2 * Real.exp (-α * x))
  have hderiv : ∀ x ∈ Set.uIcc 0 u, HasDerivAt F ((u - x) * Real.exp (-α * x)) x := fun x _ => by
    have hlin : HasDerivAt (fun t => (α * (u - t) - 1) / α ^ 2) (-α / α ^ 2) x := by
      convert ((((hasDerivAt_id' x).const_sub u).const_mul α).sub_const 1).div_const (α ^ 2) using 1
      ring
    have hexp := ((hasDerivAt_id' x).const_mul (-α)).exp
    convert (hlin.fun_mul hexp).neg using 1
    field_simp [hα.ne']
    ring
  have hint : IntervalIntegrable (fun x => (u - x) * Real.exp (-α * x)) volume 0 u :=
    (by fun_prop : Continuous fun x => (u - x) * Real.exp (-α * x)).intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, sub_zero, mul_zero, Real.exp_zero, mul_one]
  field_simp [hα.ne']
  ring

def stripNu (u : ℝ) : ℝ :=
  3 / 64 * Real.exp (3 / 2 * u) + 1 / 64 * Real.exp (-(1 / 2) * u)

theorem stripNu_pos (u : ℝ) : 0 < stripNu u := by
  unfold stripNu; positivity

def stripMFun (u : ℝ) : ℝ :=
  Real.sqrt (stripNu u) * hinge u

def stripKernel (u v : ℝ) : ℝ :=
  Real.sqrt (stripNu u) * joint u v * Real.sqrt (stripNu v)

def stripAmScalar (u : ℝ) : ℝ :=
  (1 / 252 * u + 1 / 5292) * Real.exp (-3 * u) +
  1 / 972 * Real.exp (-(9 / 2) * u) +
  1 / 33124 * Real.exp (-(13 / 2) * u)

def stripAmFun (u : ℝ) : ℝ :=
  Real.sqrt (stripNu u) * stripAmScalar u

theorem stripKernel_symm (u v : ℝ) : stripKernel u v = stripKernel v u := by
  unfold stripKernel joint
  rw [max_comm, abs_sub_comm]
  ring

theorem stripKernel_nonneg (u v : ℝ) : 0 ≤ stripKernel u v := by
  unfold stripKernel joint
  positivity

theorem joint_eq_gram {u v : ℝ} (hM : 0 ≤ max u v) :
    joint u v = ∫ a in Set.Ioi (0 : ℝ),
      3 * Real.exp (-3 * a) * max (a - u) 0 * max (a - v) 0 := by
  let M := max u v
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M := (Set.Ioc_union_Ioi_eq_Ioi hM).symm
  have hdisj : Disjoint (Set.Ioc 0 M) (Set.Ioi M) := Set.Ioc_disjoint_Ioi_same
  have hzero : Set.EqOn (fun a => 3 * Real.exp (-3 * a) * max (a - u) 0 * max (a - v) 0) 0
      (Set.Ioc 0 M) := by
    intro a ha
    have haM : a ≤ M := ha.2
    rcases le_total u v with huv | hvu
    · have : a ≤ v := by simpa only [M, max_eq_right huv] using haM
      simp [max_eq_right (sub_nonpos.mpr this)]
    · have : a ≤ u := by simpa only [M, max_eq_left hvu] using haM
      simp [max_eq_right (sub_nonpos.mpr this)]
  let d := |u - v|
  have hpos_eq : Set.EqOn (fun a => 3 * Real.exp (-3 * a) * max (a - u) 0 * max (a - v) 0)
      (fun a => 3 * ((a - M) ^ 2 * Real.exp (-3 * a) + d * ((a - M) * Real.exp (-3 * a))))
      (Set.Ioi M) := by
    intro a ha
    have haM : M < a := ha
    have hau : u ≤ a := (le_max_left u v).trans haM.le
    have hav : v ≤ a := (le_max_right u v).trans haM.le
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr hau), max_eq_left (sub_nonneg.mpr hav)]
    rcases le_total u v with huv | hvu
    · have hM' : M = v := max_eq_right huv
      have hd' : d = v - u := by dsimp only [d]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      rw [hM', hd']; ring
    · have hM' : M = u := max_eq_left hvu
      have hd' : d = u - v := by dsimp only [d]; rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      rw [hM', hd']; ring

  have hshift :
      (∫ a in Set.Ioi M, 3 * ((a - M) ^ 2 * Real.exp (-3 * a) + d * ((a - M) * Real.exp (-3 * a)))) =
      3 * Real.exp (-3 * M) *
        ((∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-3 * t)) +
         d * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-3 * t)) := by
    have heq_shift :
        (∫ a in Set.Ioi M, 3 * ((a - M) ^ 2 * Real.exp (-3 * a) + d * ((a - M) * Real.exp (-3 * a)))) =
        ∫ t in Set.Ioi (0 : ℝ),
          3 * Real.exp (-3 * M) * (t ^ 2 * Real.exp (-3 * t) + d * (t * Real.exp (-3 * t))) := by
      rw [integral_Ioi_shift M]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have hexp : Real.exp (-3 * (t + M)) = Real.exp (-3 * M) * Real.exp (-3 * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [add_sub_cancel_right, hexp]
      ring
    rw [heq_shift, integral_const_mul,
      integral_add (int_Ioi_sq_exp (by norm_num)).2 (int_const_mul' d (int_Ioi_mul_exp (by norm_num)).2),
      integral_const_mul]
  have hint_IoiM : IntegrableOn
      (fun a => 3 * Real.exp (-3 * a) * max (a - u) 0 * max (a - v) 0) (Set.Ioi M) volume := by
    rw [integrableOn_congr_fun hpos_eq measurableSet_Ioi, integrableOn_Ioi_shift]
    have hint0 : IntegrableOn
        (fun t => 3 * Real.exp (-3 * M) * (t ^ 2 * Real.exp (-3 * t) + d * (t * Real.exp (-3 * t))))
        (Set.Ioi (0 : ℝ)) volume :=
      int_const_mul' _ (int_add' (int_Ioi_sq_exp (by norm_num)).2
        (int_const_mul' d (int_Ioi_mul_exp (by norm_num)).2))
    refine hint0.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have hexp : Real.exp (-3 * (t + M)) = Real.exp (-3 * M) * Real.exp (-3 * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [add_sub_cancel_right, hexp]
    ring
  have hint_Ioc : IntegrableOn
      (fun a => 3 * Real.exp (-3 * a) * max (a - u) 0 * max (a - v) 0) (Set.Ioc 0 M) volume :=
    (integrableOn_zero).congr_fun hzero.symm measurableSet_Ioc
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_IoiM,
    setIntegral_congr_fun measurableSet_Ioc hzero,
    show (∫ x in Set.Ioc 0 M, (0 : ℝ → ℝ) x) = 0 from integral_zero _ _, zero_add,
    setIntegral_congr_fun measurableSet_Ioi hpos_eq, hshift,
    (int_Ioi_sq_exp (by norm_num)).1, (int_Ioi_mul_exp (by norm_num)).1]
  unfold joint
  dsimp only [M, d]
  ring

theorem strip_Am_pointwise {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in Set.Ioi (0 : ℝ), joint u v * hinge v * stripNu v) = stripAmScalar u ∧
    IntegrableOn (fun v => joint u v * hinge v * stripNu v) (Set.Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun v => joint u v * hinge v * stripNu v
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 u ∪ Set.Ioi u := (Set.Ioc_union_Ioi_eq_Ioi hu).symm
  have hdisj : Disjoint (Set.Ioc 0 u) (Set.Ioi u) := Set.Ioc_disjoint_Ioi_same

  have heq1 : Set.EqOn g (fun v =>
      (3 / 64 / 3 * Real.exp (-3 * u)) *
        ((2 / 9) * Real.exp (-(3 / 2) * v) + (1 / 3) * ((u - v) * Real.exp (-(3 / 2) * v))) +
      (1 / 64 / 3 * Real.exp (-3 * u)) *
        ((2 / 9) * Real.exp (-(7 / 2) * v) + (1 / 3) * ((u - v) * Real.exp (-(7 / 2) * v))))
      (Set.Ioc 0 u) := by
    intro v hv
    have hvu : v ≤ u := hv.2
    simp only [g, joint, hinge, stripNu, max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
    have e1 : Real.exp (-3 * v) * Real.exp (3 / 2 * v) = Real.exp (-(3 / 2) * v) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-3 * v) * Real.exp (-(1 / 2) * v) = Real.exp (-(7 / 2) * v) := by
      rw [← Real.exp_add]; ring_nf
    calc
      Real.exp (-3 * u) * (2 / 9 + (u - v) / 3) * (Real.exp (-3 * v) / 3) *
          (3 / 64 * Real.exp (3 / 2 * v) + 1 / 64 * Real.exp (-(1 / 2) * v))
        = 3 / 64 / 3 * Real.exp (-3 * u) * (2 / 9 + (u - v) / 3) * (Real.exp (-3 * v) * Real.exp (3 / 2 * v)) +
          1 / 64 / 3 * Real.exp (-3 * u) * (2 / 9 + (u - v) / 3) * (Real.exp (-3 * v) * Real.exp (-(1 / 2) * v)) := by ring
      _ = _ := by rw [e1, e2]; ring
  have hint1 : IntegrableOn g (Set.Ioc 0 u) volume := by
    have hcont : Continuous g := by unfold g joint hinge stripNu; fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hval1 : (∫ v in Set.Ioc 0 u, g v) =
      (3 / 64 / 3 * Real.exp (-3 * u)) *
        ((2 / 9) * ((1 - Real.exp (-(3 / 2) * u)) / (3 / 2)) +
         (1 / 3) * (u / (3 / 2) - (1 - Real.exp (-(3 / 2) * u)) / (3 / 2) ^ 2)) +
      (1 / 64 / 3 * Real.exp (-3 * u)) *
        ((2 / 9) * ((1 - Real.exp (-(7 / 2) * u)) / (7 / 2)) +
         (1 / 3) * (u / (7 / 2) - (1 - Real.exp (-(7 / 2) * u)) / (7 / 2) ^ 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc heq1]
    have ci {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Set.Ioc 0 u) volume :=
      hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_const_mul, integral_const_mul,
      integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      int_Ioc_exp hu (by norm_num), int_Ioc_sub_mul_exp hu (by norm_num),
      int_Ioc_exp hu (by norm_num), int_Ioc_sub_mul_exp hu (by norm_num)]

  have heq2 : Set.EqOn g (fun v =>
      (3 / 64 / 3) * ((2 / 9) * Real.exp (-(9 / 2) * v) + (1 / 3) * ((v - u) * Real.exp (-(9 / 2) * v))) +
      (1 / 64 / 3) * ((2 / 9) * Real.exp (-(13 / 2) * v) + (1 / 3) * ((v - u) * Real.exp (-(13 / 2) * v))))
      (Set.Ioi u) := by
    intro v hv
    have huv : u ≤ v := (Set.mem_Ioi.mp hv).le
    dsimp only [g]
    unfold joint hinge stripNu
    rw [max_eq_right huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    have e1 : Real.exp (-3 * v) * Real.exp (-3 * v) * Real.exp (3 / 2 * v) = Real.exp (-(9 / 2) * v) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (-3 * v) * Real.exp (-3 * v) * Real.exp (-(1 / 2) * v) = Real.exp (-(13 / 2) * v) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc
      Real.exp (-3 * v) * (2 / 9 + (v - u) / 3) * (Real.exp (-3 * v) / 3) *
          (3 / 64 * Real.exp (3 / 2 * v) + 1 / 64 * Real.exp (-(1 / 2) * v))
        = 3 / 64 / 3 * (2 / 9 + (v - u) / 3) * (Real.exp (-3 * v) * Real.exp (-3 * v) * Real.exp (3 / 2 * v)) +
          1 / 64 / 3 * (2 / 9 + (v - u) / 3) * (Real.exp (-3 * v) * Real.exp (-3 * v) * Real.exp (-(1 / 2) * v)) := by ring
      _ = _ := by rw [e1, e2]; ring
  have ha1 := (int_Ioi_exp_from (u := u) (α := 9 / 2) (by norm_num)).2
  have ha2 := (int_Ioi_sub_mul_exp_from (u := u) (α := 9 / 2) (by norm_num)).2
  have hb1 := (int_Ioi_exp_from (u := u) (α := 13 / 2) (by norm_num)).2
  have hb2 := (int_Ioi_sub_mul_exp_from (u := u) (α := 13 / 2) (by norm_num)).2
  have hpart_a := int_const_mul' (3 / 64 / 3) (int_add' (int_const_mul' (2 / 9) ha1) (int_const_mul' (1 / 3) ha2))
  have hpart_b := int_const_mul' (1 / 64 / 3) (int_add' (int_const_mul' (2 / 9) hb1) (int_const_mul' (1 / 3) hb2))
  have hint2_rhs := int_add' hpart_a hpart_b
  have hint2 : IntegrableOn g (Set.Ioi u) volume :=
    IntegrableOn.congr_fun hint2_rhs heq2.symm measurableSet_Ioi
  have hval2 : (∫ v in Set.Ioi u, g v) =
      (3 / 64 / 3) * ((2 / 9) * (Real.exp (-(9 / 2) * u) / (9 / 2)) +
        (1 / 3) * (Real.exp (-(9 / 2) * u) / (9 / 2) ^ 2)) +
      (1 / 64 / 3) * ((2 / 9) * (Real.exp (-(13 / 2) * u) / (13 / 2)) +
        (1 / 3) * (Real.exp (-(13 / 2) * u) / (13 / 2) ^ 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq2,
      integral_add hpart_a hpart_b,
      integral_const_mul, integral_const_mul,
      integral_add (int_const_mul' (2 / 9) ha1) (int_const_mul' (1 / 3) ha2),
      integral_add (int_const_mul' (2 / 9) hb1) (int_const_mul' (1 / 3) hb2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      (int_Ioi_exp_from (u := u) (by norm_num)).1,
      (int_Ioi_sub_mul_exp_from (u := u) (by norm_num)).1,
      (int_Ioi_exp_from (u := u) (by norm_num)).1,
      (int_Ioi_sub_mul_exp_from (u := u) (by norm_num)).1]
  refine ⟨?_, ?_⟩
  · rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2, hval1, hval2]
    have e2 : Real.exp (-3 * u) * Real.exp (-(7 / 2) * u) = Real.exp (-(13 / 2) * u) := by
      rw [← Real.exp_add]; ring_nf
    unfold stripAmScalar
    linear_combination -(1 / 5292) * e2
  · rw [hsplit]; exact hint1.union hint2

theorem strip_c1_integral :
    2 * (∫ u in Set.Ioi (0 : ℝ), stripMFun u ^ 2) = 1 / 351 ∧
    IntegrableOn (fun u => stripMFun u ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  have heq : (fun u => stripMFun u ^ 2) = fun u =>
      (3 / 64 / 9) * Real.exp (-(9 / 2) * u) + (1 / 64 / 9) * Real.exp (-(13 / 2) * u) := by
    funext u
    unfold stripMFun hinge
    rw [mul_pow, Real.sq_sqrt (stripNu_pos u).le]
    unfold stripNu
    have e1 : Real.exp (3 / 2 * u) * Real.exp (-3 * u) ^ 2 = Real.exp (-(9 / 2) * u) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(1 / 2) * u) * Real.exp (-3 * u) ^ 2 = Real.exp (-(13 / 2) * u) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination (3 / 64 / 9) * e1 + (1 / 64 / 9) * e2
  rw [heq]
  have h1 := int_Ioi_exp (α := 9 / 2) (by norm_num)
  have h2 := int_Ioi_exp (α := 13 / 2) (by norm_num)
  have ht1 := int_const_mul' (3 / 64 / 9) h1.2
  have ht2 := int_const_mul' (1 / 64 / 9) h2.2
  refine ⟨?_, int_add' ht1 ht2⟩
  rw [integral_add ht1 ht2, integral_const_mul, integral_const_mul, h1.1, h2.1]
  norm_num

theorem strip_c2_integral :
    2 * (∫ u in Set.Ioi (0 : ℝ), stripMFun u * stripAmFun u) = 4909 / 315394560 ∧
    IntegrableOn (fun u => stripMFun u * stripAmFun u) (Set.Ioi (0 : ℝ)) volume := by
  have heq : (fun u => stripMFun u * stripAmFun u) = fun u =>
      ((1 / 252) * (1 / 64)) * (u * Real.exp (-(9 / 2) * u)) +
      ((1 / 5292) * (1 / 64)) * Real.exp (-(9 / 2) * u) +
      ((1 / 972) * (1 / 64)) * Real.exp (-6 * u) +
      ((1 / 33124) * (1 / 64)) * Real.exp (-8 * u) +
      ((1 / 252) * (1 / 192)) * (u * Real.exp (-(13 / 2) * u)) +
      ((1 / 5292) * (1 / 192)) * Real.exp (-(13 / 2) * u) +
      ((1 / 972) * (1 / 192)) * Real.exp (-8 * u) +
      ((1 / 33124) * (1 / 192)) * Real.exp (-10 * u) := by
    funext u
    unfold stripMFun stripAmFun hinge stripAmScalar
    have hsq : Real.sqrt (stripNu u) * Real.sqrt (stripNu u) = stripNu u :=
      Real.mul_self_sqrt (stripNu_pos u).le
    calc
      Real.sqrt (stripNu u) * (Real.exp (-3 * u) / 3) *
          (Real.sqrt (stripNu u) * ((1 / 252 * u + 1 / 5292) * Real.exp (-3 * u) +
            1 / 972 * Real.exp (-(9 / 2) * u) + 1 / 33124 * Real.exp (-(13 / 2) * u)))
        = (Real.sqrt (stripNu u) * Real.sqrt (stripNu u)) * (Real.exp (-3 * u) / 3) *
            ((1 / 252 * u + 1 / 5292) * Real.exp (-3 * u) +
              1 / 972 * Real.exp (-(9 / 2) * u) + 1 / 33124 * Real.exp (-(13 / 2) * u)) := by ring
      _ = stripNu u * (Real.exp (-3 * u) / 3) *
            ((1 / 252 * u + 1 / 5292) * Real.exp (-3 * u) +
              1 / 972 * Real.exp (-(9 / 2) * u) + 1 / 33124 * Real.exp (-(13 / 2) * u)) := by rw [hsq]
      _ = _ := by
        unfold stripNu
        have e1 : Real.exp (3 / 2 * u) * Real.exp (-3 * u) * Real.exp (-3 * u) = Real.exp (-(9 / 2) * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have e2 : Real.exp (3 / 2 * u) * Real.exp (-3 * u) * Real.exp (-(9 / 2) * u) = Real.exp (-6 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have e3 : Real.exp (3 / 2 * u) * Real.exp (-3 * u) * Real.exp (-(13 / 2) * u) = Real.exp (-8 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have e4 : Real.exp (-(1 / 2) * u) * Real.exp (-3 * u) * Real.exp (-3 * u) = Real.exp (-(13 / 2) * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have e5 : Real.exp (-(1 / 2) * u) * Real.exp (-3 * u) * Real.exp (-(9 / 2) * u) = Real.exp (-8 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have e6 : Real.exp (-(1 / 2) * u) * Real.exp (-3 * u) * Real.exp (-(13 / 2) * u) = Real.exp (-10 * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        linear_combination
          ((1 / 252 * u + 1 / 5292) * (1 / 64)) * e1 +
          ((1 / 972) * (1 / 64)) * e2 +
          ((1 / 33124) * (1 / 64)) * e3 +
          ((1 / 252 * u + 1 / 5292) * (1 / 192)) * e4 +
          ((1 / 972) * (1 / 192)) * e5 +
          ((1 / 33124) * (1 / 192)) * e6
  rw [heq]
  have i1 := int_Ioi_mul_exp (α := 9 / 2) (by norm_num)
  have i2 := int_Ioi_exp (α := 9 / 2) (by norm_num)
  have i3 := int_Ioi_exp (α := 6) (by norm_num)
  have i4 := int_Ioi_exp (α := 8) (by norm_num)
  have i5 := int_Ioi_mul_exp (α := 13 / 2) (by norm_num)
  have i6 := int_Ioi_exp (α := 13 / 2) (by norm_num)
  have i8 := int_Ioi_exp (α := 10) (by norm_num)
  have t1 := int_const_mul' ((1 / 252) * (1 / 64)) i1.2
  have t2 := int_const_mul' ((1 / 5292) * (1 / 64)) i2.2
  have t3 := int_const_mul' ((1 / 972) * (1 / 64)) i3.2
  have t4 := int_const_mul' ((1 / 33124) * (1 / 64)) i4.2
  have t5 := int_const_mul' ((1 / 252) * (1 / 192)) i5.2
  have t6 := int_const_mul' ((1 / 5292) * (1 / 192)) i6.2
  have t7 := int_const_mul' ((1 / 972) * (1 / 192)) i4.2
  have t8 := int_const_mul' ((1 / 33124) * (1 / 192)) i8.2
  have s12 := int_add' t1 t2
  have s13 := int_add' s12 t3
  have s14 := int_add' s13 t4
  have s15 := int_add' s14 t5
  have s16 := int_add' s15 t6
  have s17 := int_add' s16 t7
  have s18 := int_add' s17 t8
  refine ⟨?_, s18⟩
  rw [integral_add s17 t8, integral_add s16 t7, integral_add s15 t6, integral_add s14 t5,
    integral_add s13 t4, integral_add s12 t3, integral_add t1 t2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    i1.1, i2.1, i3.1, i4.1, i5.1, i6.1, i8.1]
  norm_num

theorem strip_c3_integral :
    2 * (∫ u in Set.Ioi (0 : ℝ), stripAmFun u ^ 2) = 41237423 / 430021558886400 ∧
    IntegrableOn (fun u => stripAmFun u ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  let a1 : ℝ := 1 / 252
  let a0 : ℝ := 1 / 5292
  let b1 : ℝ := 1 / 972
  let b2 : ℝ := 1 / 33124
  let r1 : ℝ := 3 / 64
  let r2 : ℝ := 1 / 64
  have hsingle (r lam : ℝ) (h1 : 0 < 6 - lam) (h2 : 0 < 15 / 2 - lam) (h3 : 0 < 19 / 2 - lam)
      (h4 : 0 < 9 - lam) (h5 : 0 < 11 - lam) (h6 : 0 < 13 - lam) :
      (∫ u in Set.Ioi (0 : ℝ), r * Real.exp (lam * u) * stripAmScalar u ^ 2) =
        r * (a1 ^ 2 * (2 / (6 - lam) ^ 3) + 2 * a1 * a0 * (1 / (6 - lam) ^ 2) + a0 ^ 2 * (1 / (6 - lam)) +
             2 * a1 * b1 * (1 / (15 / 2 - lam) ^ 2) + 2 * a0 * b1 * (1 / (15 / 2 - lam)) +
             2 * a1 * b2 * (1 / (19 / 2 - lam) ^ 2) + 2 * a0 * b2 * (1 / (19 / 2 - lam)) +
             b1 ^ 2 * (1 / (9 - lam)) + 2 * b1 * b2 * (1 / (11 - lam)) + b2 ^ 2 * (1 / (13 - lam))) ∧
      IntegrableOn (fun u => r * Real.exp (lam * u) * stripAmScalar u ^ 2) (Set.Ioi (0 : ℝ)) volume := by
    have heq : (fun u => r * Real.exp (lam * u) * stripAmScalar u ^ 2) = fun u =>
        r * (
          (a1 ^ 2 * (u ^ 2 * Real.exp (-(6 - lam) * u)) +
           (2 * a1 * a0) * (u * Real.exp (-(6 - lam) * u)) +
           a0 ^ 2 * Real.exp (-(6 - lam) * u)) +
          ((2 * a1 * b1) * (u * Real.exp (-(15 / 2 - lam) * u)) +
           (2 * a0 * b1) * Real.exp (-(15 / 2 - lam) * u)) +
          ((2 * a1 * b2) * (u * Real.exp (-(19 / 2 - lam) * u)) +
           (2 * a0 * b2) * Real.exp (-(19 / 2 - lam) * u)) +
          (b1 ^ 2 * Real.exp (-(9 - lam) * u) +
           (2 * b1 * b2) * Real.exp (-(11 - lam) * u) +
           b2 ^ 2 * Real.exp (-(13 - lam) * u))) := by
      funext u
      unfold stripAmScalar
      have e1 : Real.exp (lam * u) * Real.exp (-3 * u) ^ 2 = Real.exp (-(6 - lam) * u) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have e2 : Real.exp (lam * u) * (Real.exp (-3 * u) * Real.exp (-(9 / 2) * u)) =
          Real.exp (-(15 / 2 - lam) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have e3 : Real.exp (lam * u) * (Real.exp (-3 * u) * Real.exp (-(13 / 2) * u)) =
          Real.exp (-(19 / 2 - lam) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have e4 : Real.exp (lam * u) * Real.exp (-(9 / 2) * u) ^ 2 = Real.exp (-(9 - lam) * u) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have e5 : Real.exp (lam * u) * (Real.exp (-(9 / 2) * u) * Real.exp (-(13 / 2) * u)) =
          Real.exp (-(11 - lam) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have e6 : Real.exp (lam * u) * Real.exp (-(13 / 2) * u) ^ 2 = Real.exp (-(13 - lam) * u) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
      dsimp only [a1, a0, b1, b2]
      linear_combination
        (r * (a1 * u + a0) ^ 2) * e1 +
        (r * 2 * (a1 * u + a0) * b1) * e2 +
        (r * 2 * (a1 * u + a0) * b2) * e3 +
        (r * b1 ^ 2) * e4 +
        (r * 2 * b1 * b2) * e5 +
        (r * b2 ^ 2) * e6
    rw [heq]
    have s1 := int_Ioi_sq_exp h1
    have m1 := int_Ioi_mul_exp h1
    have z1 := int_Ioi_exp h1
    have m2 := int_Ioi_mul_exp h2
    have z2 := int_Ioi_exp h2
    have m3 := int_Ioi_mul_exp h3
    have z3 := int_Ioi_exp h3
    have z4 := int_Ioi_exp h4
    have z5 := int_Ioi_exp h5
    have z6 := int_Ioi_exp h6
    have g1 := int_add' (int_add' (int_const_mul' (a1 ^ 2) s1.2) (int_const_mul' (2 * a1 * a0) m1.2))
      (int_const_mul' (a0 ^ 2) z1.2)
    have g2 := int_add' (int_const_mul' (2 * a1 * b1) m2.2) (int_const_mul' (2 * a0 * b1) z2.2)
    have g3 := int_add' (int_const_mul' (2 * a1 * b2) m3.2) (int_const_mul' (2 * a0 * b2) z3.2)
    have g4 := int_add' (int_add' (int_const_mul' (b1 ^ 2) z4.2) (int_const_mul' (2 * b1 * b2) z5.2))
      (int_const_mul' (b2 ^ 2) z6.2)
    have g12 := int_add' g1 g2
    have g13 := int_add' g12 g3
    have g14 := int_add' g13 g4
    refine ⟨?_, int_const_mul' r g14⟩
    rw [integral_const_mul,
      integral_add g13 g4,
      integral_add g12 g3,
      integral_add g1 g2,
      integral_add (int_add' (int_const_mul' (a1 ^ 2) s1.2) (int_const_mul' (2 * a1 * a0) m1.2))
        (int_const_mul' (a0 ^ 2) z1.2),
      integral_add (int_const_mul' (a1 ^ 2) s1.2) (int_const_mul' (2 * a1 * a0) m1.2),
      integral_add (int_const_mul' (2 * a1 * b1) m2.2) (int_const_mul' (2 * a0 * b1) z2.2),
      integral_add (int_const_mul' (2 * a1 * b2) m3.2) (int_const_mul' (2 * a0 * b2) z3.2),
      integral_add (int_add' (int_const_mul' (b1 ^ 2) z4.2) (int_const_mul' (2 * b1 * b2) z5.2))
        (int_const_mul' (b2 ^ 2) z6.2),
      integral_add (int_const_mul' (b1 ^ 2) z4.2) (int_const_mul' (2 * b1 * b2) z5.2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      s1.1, m1.1, z1.1, m2.1, z2.1, m3.1, z3.1, z4.1, z5.1, z6.1]
    ring
  have hpart1 := hsingle r1 (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hpart2 := hsingle r2 (-(1 / 2)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hsum : (fun u => stripAmFun u ^ 2) = fun u =>
      r1 * Real.exp (3 / 2 * u) * stripAmScalar u ^ 2 +
      r2 * Real.exp (-(1 / 2) * u) * stripAmScalar u ^ 2 := by
    funext u
    unfold stripAmFun
    rw [mul_pow, Real.sq_sqrt (stripNu_pos u).le]
    unfold stripNu; dsimp only [r1, r2]; ring
  rw [hsum]
  refine ⟨?_, hpart1.2.add hpart2.2⟩
  rw [integral_add hpart1.2 hpart2.2, hpart1.1, hpart2.1]
  dsimp only [a1, a0, b1, b2, r1, r2]
  norm_num

theorem stripA_hs_integral :
    (∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ), stripKernel u v ^ 2) = 703 / 17248140 ∧
    Integrable (fun p : ℝ × ℝ => stripKernel p.1 p.2 ^ 2) (Stripμ.prod Stripμ) := by

  have hupper_inner (u : ℝ) :
      (∫ v in Set.Ioi u, stripKernel u v ^ 2) =
      stripNu u * (
        (3 / 64) * Real.exp (-(9 / 2) * u) * (4 / 81 / (9 / 2) + 4 / 27 / (9 / 2) ^ 2 + 2 / 9 / (9 / 2) ^ 3) +
        (1 / 64) * Real.exp (-(13 / 2) * u) * (4 / 81 / (13 / 2) + 4 / 27 / (13 / 2) ^ 2 + 2 / 9 / (13 / 2) ^ 3)) ∧
      IntegrableOn (fun v => stripKernel u v ^ 2) (Set.Ioi u) volume := by
    have hpre : (fun t : ℝ => t + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by ext t; simp
    have hterm (r lam : ℝ) (hs : 0 < 6 - lam) :
        (∫ t in Set.Ioi (0 : ℝ),
          r * Real.exp (lam * (t + u)) * (Real.exp (-3 * (t + u)) * (2 / 9 + t / 3)) ^ 2) =
        r * Real.exp (-(6 - lam) * u) * (4 / 81 / (6 - lam) + 4 / 27 / (6 - lam) ^ 2 + 2 / 9 / (6 - lam) ^ 3) ∧
        IntegrableOn (fun t =>
          r * Real.exp (lam * (t + u)) * (Real.exp (-3 * (t + u)) * (2 / 9 + t / 3)) ^ 2)
          (Set.Ioi (0 : ℝ)) volume := by
      have heq : (fun t => r * Real.exp (lam * (t + u)) * (Real.exp (-3 * (t + u)) * (2 / 9 + t / 3)) ^ 2) =
          fun t => (r * Real.exp (-(6 - lam) * u)) *
            ((4 / 81) * Real.exp (-(6 - lam) * t) +
             (4 / 27) * (t * Real.exp (-(6 - lam) * t)) +
             (1 / 9) * (t ^ 2 * Real.exp (-(6 - lam) * t))) := by
        funext t
        have he : Real.exp (lam * (t + u)) * Real.exp (-3 * (t + u)) ^ 2 =
            Real.exp (-(6 - lam) * u) * Real.exp (-(6 - lam) * t) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        linear_combination (r * (2 / 9 + t / 3) ^ 2) * he
      rw [heq]
      have z0 := int_Ioi_exp hs
      have z1 := int_Ioi_mul_exp hs
      have z2 := int_Ioi_sq_exp hs
      have kz0 := int_const_mul' (4 / 81) z0.2
      have kz1 := int_const_mul' (4 / 27) z1.2
      have kz2 := int_const_mul' (1 / 9) z2.2
      have kz01 := int_add' kz0 kz1
      have hint := int_const_mul' (r * Real.exp (-(6 - lam) * u)) (int_add' kz01 kz2)
      refine ⟨?_, hint⟩
      rw [integral_const_mul,
        integral_add kz01 kz2,
        integral_add kz0 kz1,
        integral_const_mul, integral_const_mul, integral_const_mul, z0.1, z1.1, z2.1]
      ring
    have h1 := hterm (3 / 64) (3 / 2) (by norm_num)
    have h2 := hterm (1 / 64) (-(1 / 2)) (by norm_num)
    have hcomp_eq : Set.EqOn (fun t => stripKernel u (t + u) ^ 2)
        (fun t => stripNu u * (
          3 / 64 * Real.exp (3 / 2 * (t + u)) * (Real.exp (-3 * (t + u)) * (2 / 9 + t / 3)) ^ 2 +
          1 / 64 * Real.exp (-(1 / 2) * (t + u)) * (Real.exp (-3 * (t + u)) * (2 / 9 + t / 3)) ^ 2))
        (Set.Ioi (0 : ℝ)) := by
      intro t ht
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      dsimp only
      unfold stripKernel joint
      rw [mul_pow, mul_pow, Real.sq_sqrt (stripNu_pos u).le, Real.sq_sqrt (stripNu_pos (t + u)).le,
        max_eq_right (by linarith : u ≤ t + u), show u - (t + u) = -t by ring, abs_neg, abs_of_nonneg ht0]
      unfold stripNu; ring
    have hint_t : IntegrableOn (fun t => stripKernel u (t + u) ^ 2) (Set.Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun (int_const_mul' (stripNu u) (int_add' h1.2 h2.2)) hcomp_eq.symm measurableSet_Ioi
    have hint_v : IntegrableOn (fun v => stripKernel u v ^ 2) (Set.Ioi u) volume :=
      (integrableOn_Ioi_shift u (fun v => stripKernel u v ^ 2)).mpr hint_t
    refine ⟨?_, hint_v⟩
    rw [integral_Ioi_shift u,
      setIntegral_congr_fun measurableSet_Ioi hcomp_eq,
      integral_const_mul, integral_add h1.2 h2.2, h1.1, h2.1]
    norm_num

  let cA : ℝ := 4 / 81 / (9 / 2) + 4 / 27 / (9 / 2) ^ 2 + 2 / 9 / (9 / 2) ^ 3
  let cB : ℝ := 4 / 81 / (13 / 2) + 4 / 27 / (13 / 2) ^ 2 + 2 / 9 / (13 / 2) ^ 3
  have hupper_tot :
      (∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi u, stripKernel u v ^ 2) = 703 / 34496280 ∧
      IntegrableOn (fun u => ∫ v in Set.Ioi u, stripKernel u v ^ 2) (Set.Ioi (0 : ℝ)) volume := by
    have heq : (fun u => ∫ v in Set.Ioi u, stripKernel u v ^ 2) = fun u =>
        ((3 / 64) * (3 / 64) * cA) * Real.exp (-3 * u) +
        ((3 / 64) * (1 / 64) * cB + (1 / 64) * (3 / 64) * cA) * Real.exp (-5 * u) +
        ((1 / 64) * (1 / 64) * cB) * Real.exp (-7 * u) := by
      funext u
      rw [(hupper_inner u).1]
      unfold stripNu
      have e1 : Real.exp (3 / 2 * u) * Real.exp (-(9 / 2) * u) = Real.exp (-3 * u) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (3 / 2 * u) * Real.exp (-(13 / 2) * u) = Real.exp (-5 * u) := by
        rw [← Real.exp_add]; ring_nf
      have e3 : Real.exp (-(1 / 2) * u) * Real.exp (-(9 / 2) * u) = Real.exp (-5 * u) := by
        rw [← Real.exp_add]; ring_nf
      have e4 : Real.exp (-(1 / 2) * u) * Real.exp (-(13 / 2) * u) = Real.exp (-7 * u) := by
        rw [← Real.exp_add]; ring_nf
      dsimp only [cA, cB]
      linear_combination
        ((3 / 64) * (3 / 64) * cA) * e1 +
        ((3 / 64) * (1 / 64) * cB) * e2 +
        ((1 / 64) * (3 / 64) * cA) * e3 +
        ((1 / 64) * (1 / 64) * cB) * e4
    rw [heq]
    have i3 := int_Ioi_exp (α := 3) (by norm_num)
    have i5 := int_Ioi_exp (α := 5) (by norm_num)
    have i7 := int_Ioi_exp (α := 7) (by norm_num)
    have ki3 := int_const_mul' ((3 / 64) * (3 / 64) * cA) i3.2
    have ki5 := int_const_mul' ((3 / 64) * (1 / 64) * cB + (1 / 64) * (3 / 64) * cA) i5.2
    have ki7 := int_const_mul' ((1 / 64) * (1 / 64) * cB) i7.2
    have ki35 := int_add' ki3 ki5
    refine ⟨?_, int_add' ki35 ki7⟩
    rw [integral_add ki35 ki7,
      integral_add ki3 ki5,
      integral_const_mul, integral_const_mul, integral_const_mul, i3.1, i5.1, i7.1]
    dsimp only [cA, cB]
    norm_num

  have hmeas_K2 : Measurable (fun p : ℝ × ℝ => stripKernel p.1 p.2 ^ 2) := by
    unfold stripKernel joint stripNu
    fun_prop
  have hlt_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (if p.1 < p.2 then stripKernel p.1 p.2 ^ 2 else 0)) :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hmeas_K2 measurable_const).ennreal_ofReal
  have hgt_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (if p.2 < p.1 then stripKernel p.1 p.2 ^ 2 else 0)) :=
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hmeas_K2 measurable_const).ennreal_ofReal
  have heq_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (if p.1 = p.2 then stripKernel p.1 p.2 ^ 2 else 0)) :=
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) hmeas_K2 measurable_const).ennreal_ofReal
  have hupper_prod :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (if p.1 < p.2 then stripKernel p.1 p.2 ^ 2 else 0) ∂(Stripμ.prod Stripμ) =
      ENNReal.ofReal (703 / 34496280) := by
    rw [lintegral_prod _ hlt_meas.aemeasurable]
    have hcongr : Set.EqOn
        (fun u => ∫⁻ v, ENNReal.ofReal (if u < v then stripKernel u v ^ 2 else 0) ∂Stripμ)
        (fun u => ENNReal.ofReal (∫ v in Set.Ioi u, stripKernel u v ^ 2))
        (Set.Ioi (0 : ℝ)) := by
      intro u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hsub : Set.Ioi u ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hu0
      have hind : Set.EqOn
          (fun v => ENNReal.ofReal (if u < v then stripKernel u v ^ 2 else 0))
          ((Set.Ioi u).indicator fun v => ENNReal.ofReal (stripKernel u v ^ 2))
          (Set.Ioi (0 : ℝ)) := by
        intro v _
        by_cases h : u < v
        · simp [h]
        · simp [h]
      calc
        ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (if u < v then stripKernel u v ^ 2 else 0)
          = ∫⁻ v in Set.Ioi (0 : ℝ),
              (Set.Ioi u).indicator (fun v => ENNReal.ofReal (stripKernel u v ^ 2)) v :=
            setLIntegral_congr_fun measurableSet_Ioi hind
        _ = ∫⁻ v in Set.Ioi u, ENNReal.ofReal (stripKernel u v ^ 2) := by
            rw [lintegral_indicator measurableSet_Ioi,
              Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]
        _ = ENNReal.ofReal (∫ v in Set.Ioi u, stripKernel u v ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal (hupper_inner u).2
              (ae_of_all _ fun v => sq_nonneg _)).symm
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hupper_tot.2
        (ae_of_all _ fun u => integral_nonneg fun v => sq_nonneg _),
      hupper_tot.1]
  have hlower_prod :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (if p.2 < p.1 then stripKernel p.1 p.2 ^ 2 else 0) ∂(Stripμ.prod Stripμ) =
      ENNReal.ofReal (703 / 34496280) := by
    rw [lintegral_prod _ hgt_meas.aemeasurable,
      lintegral_lintegral_swap hgt_meas.aemeasurable]
    have hsymm :
        (∫⁻ v, ∫⁻ u, ENNReal.ofReal (if v < u then stripKernel u v ^ 2 else 0) ∂Stripμ ∂Stripμ) =
        ∫⁻ v, ∫⁻ u, ENNReal.ofReal (if v < u then stripKernel v u ^ 2 else 0) ∂Stripμ ∂Stripμ := by
      congr 1; funext v; congr 1; funext u
      rw [stripKernel_symm u v]
    rw [hsymm, ← lintegral_prod _ hlt_meas.aemeasurable]
    exact hupper_prod
  have hdiag_prod :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (if p.1 = p.2 then stripKernel p.1 p.2 ^ 2 else 0) ∂(Stripμ.prod Stripμ) = 0 := by
    rw [lintegral_prod _ heq_meas.aemeasurable]
    have hinner (u : ℝ) :
        (∫⁻ v, ENNReal.ofReal (if u = v then stripKernel u v ^ 2 else 0) ∂Stripμ) = 0 := by
      have hae : ∀ᵐ v ∂Stripμ,
          ENNReal.ofReal (if u = v then stripKernel u v ^ 2 else 0) = 0 := by
        have hsing : Stripμ {u} = 0 := by
          apply le_antisymm _ zero_le
          calc
            Stripμ {u} ≤ volume ({u} : Set ℝ) := Measure.restrict_apply_le _ _
            _ = 0 := Real.volume_singleton
        have hne : ∀ᵐ v ∂Stripμ, v ≠ u := by
          rw [ae_iff]
          simp [hsing]
        filter_upwards [hne] with v hv
        simp [Ne.symm hv]
      exact (lintegral_eq_zero_iff' (by
        exact (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id)
          (hmeas_K2.comp (measurable_const.prodMk measurable_id)) measurable_const).ennreal_ofReal.aemeasurable)).mpr hae
    dsimp only
    simp only [hinner, lintegral_const, zero_mul]
  have htotal_lint :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (stripKernel p.1 p.2 ^ 2) ∂(Stripμ.prod Stripμ) =
      ENNReal.ofReal (703 / 17248140) := by
    have hsplit : (fun p : ℝ × ℝ => ENNReal.ofReal (stripKernel p.1 p.2 ^ 2)) = fun p =>
        (ENNReal.ofReal (if p.1 < p.2 then stripKernel p.1 p.2 ^ 2 else 0) +
         ENNReal.ofReal (if p.2 < p.1 then stripKernel p.1 p.2 ^ 2 else 0)) +
        ENNReal.ofReal (if p.1 = p.2 then stripKernel p.1 p.2 ^ 2 else 0) := by
      funext p
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, hlt.ne, not_lt_of_gt hlt]
      · simp [heq]
      · simp [hgt, hgt.ne', not_lt_of_gt hgt]
    have hlt_gt_meas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (if p.1 < p.2 then stripKernel p.1 p.2 ^ 2 else 0) +
        ENNReal.ofReal (if p.2 < p.1 then stripKernel p.1 p.2 ^ 2 else 0)) :=
      hlt_meas.add hgt_meas
    rw [hsplit,
      lintegral_add_left hlt_gt_meas _,
      lintegral_add_left hlt_meas _,
      hupper_prod, hlower_prod, hdiag_prod, add_zero,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hint_prod : Integrable (fun p : ℝ × ℝ => stripKernel p.1 p.2 ^ 2) (Stripμ.prod Stripμ) := by
    refine ⟨hmeas_K2.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun p : ℝ × ℝ => ‖stripKernel p.1 p.2 ^ 2‖ₑ) =
        fun p => ENNReal.ofReal (stripKernel p.1 p.2 ^ 2) := by
      funext p
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [hnorm, htotal_lint]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_, hint_prod⟩
  rw [← integral_prod _ hint_prod]
  have hof : ENNReal.ofReal (∫ p, stripKernel p.1 p.2 ^ 2 ∂(Stripμ.prod Stripμ)) =
      ENNReal.ofReal (703 / 17248140) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun p => sq_nonneg _)]
    exact htotal_lint
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun p => sq_nonneg _) (by norm_num)).mp hof

theorem stripMFun_memLp : MemLp stripMFun 2 Stripμ := by
  have hmeas : Measurable stripMFun := by
    unfold stripMFun stripNu hinge
    fun_prop
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr strip_c1_integral.2

theorem stripAmFun_memLp : MemLp stripAmFun 2 Stripμ := by
  have hmeas : Measurable stripAmFun := by
    unfold stripAmFun stripNu stripAmScalar
    fun_prop
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr strip_c3_integral.2

def stripM : StripH := stripMFun_memLp.toLp stripMFun

def stripAm : StripH := stripAmFun_memLp.toLp stripAmFun

private theorem stripKernel_measurable : Measurable (fun p : ℝ × ℝ => stripKernel p.1 p.2) := by
  unfold stripKernel joint stripNu
  fun_prop

private theorem stripKernel_mul_integrable (f g : StripH) :
    Integrable (fun p : ℝ × ℝ => f p.1 * stripKernel p.1 p.2 * g p.2) (Stripμ.prod Stripμ) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => f p.1 * stripKernel p.1 p.2 * g p.2) (Stripμ.prod Stripμ) :=
    (((Lp.aestronglyMeasurable f).comp_fst).mul stripKernel_measurable.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g).comp_snd
  have hf2 : Integrable (fun u => f u ^ 2) Stripμ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hg2 : Integrable (fun v => g v ^ 2) Stripμ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hdom : Integrable (fun p : ℝ × ℝ => (stripKernel p.1 p.2 ^ 2 + f p.1 ^ 2 * g p.2 ^ 2) / 2)
      (Stripμ.prod Stripμ) :=
    (stripA_hs_integral.2.add (hf2.mul_prod hg2)).div_const 2
  refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  have h1 : |f p.1 * stripKernel p.1 p.2 * g p.2| = |stripKernel p.1 p.2 * (f p.1 * g p.2)| := by
    congr 1; ring
  rw [h1]
  have hsq : 0 ≤ (|stripKernel p.1 p.2| - |f p.1 * g p.2|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  have h2 : |f p.1 * g p.2| ^ 2 = f p.1 ^ 2 * g p.2 ^ 2 := by
    rw [sq_abs, mul_pow]
  have h3 : |stripKernel p.1 p.2| ^ 2 = stripKernel p.1 p.2 ^ 2 := sq_abs _
  nlinarith

def stripAFun (f : StripH) (u : ℝ) : ℝ :=
  ∫ v, stripKernel u v * f v ∂Stripμ

theorem stripAFun_memLp_and_bound (f : StripH) :
    MemLp (stripAFun f) 2 Stripμ ∧
    (∫ u, stripAFun f u ^ 2 ∂Stripμ) ≤ (703 / 17248140) * ‖f‖ ^ 2 := by
  have hmeas_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => stripKernel p.1 p.2 * f p.2)
      (Stripμ.prod Stripμ) :=
    stripKernel_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd
  have hmeas_A : AEStronglyMeasurable (stripAFun f) Stripμ :=
    hmeas_prod.integral_prod_right'
  have hae_K : ∀ᵐ u ∂Stripμ, Integrable (fun v => stripKernel u v ^ 2) Stripμ :=
    stripA_hs_integral.2.prod_right_ae
  have hae_bound : ∀ᵐ u ∂Stripμ,
      stripAFun f u ^ 2 ≤ (∫ v, stripKernel u v ^ 2 ∂Stripμ) * ‖f‖ ^ 2 := by
    filter_upwards [hae_K] with u hu
    have hk_meas : Measurable (fun v => stripKernel u v) :=
      stripKernel_measurable.comp (measurable_const.prodMk measurable_id)
    have hk_lp : MemLp (fun v => stripKernel u v) 2 Stripμ :=
      (memLp_two_iff_integrable_sq hk_meas.aestronglyMeasurable).mpr hu
    let ku : StripH := hk_lp.toLp (fun v => stripKernel u v)
    have hinner : stripAFun f u = ⟪ku, f⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_lp.coeFn_toLp] with v hv
      simp only [RCLike.inner_apply, conj_trivial]
      dsimp only [ku]
      rw [hv, mul_comm]
    have hknorm : ‖ku‖ ^ 2 = ∫ v, stripKernel u v ^ 2 ∂Stripμ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_lp.coeFn_toLp] with v hv
      simp only [RCLike.inner_apply, conj_trivial, sq]
      dsimp only [ku]
      rw [hv]
    have hcs : |stripAFun f u| ≤ ‖ku‖ * ‖f‖ := by
      rw [hinner]; exact abs_real_inner_le_norm ku f
    have hsq : stripAFun f u ^ 2 ≤ (‖ku‖ * ‖f‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [mul_pow, hknorm] at hsq
    exact hsq
  have hdom : Integrable (fun u => (∫ v, stripKernel u v ^ 2 ∂Stripμ) * ‖f‖ ^ 2) Stripμ :=
    stripA_hs_integral.2.integral_prod_left.mul_const (‖f‖ ^ 2)
  have hint_sq : Integrable (fun u => stripAFun f u ^ 2) Stripμ := by
    refine hdom.mono' (hmeas_A.pow 2) ?_
    filter_upwards [hae_bound] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu
  have hmem : MemLp (stripAFun f) 2 Stripμ :=
    (memLp_two_iff_integrable_sq hmeas_A).mpr hint_sq
  have hle : (∫ u, stripAFun f u ^ 2 ∂Stripμ) ≤
      ∫ u, (∫ v, stripKernel u v ^ 2 ∂Stripμ) * ‖f‖ ^ 2 ∂Stripμ :=
    integral_mono_ae hint_sq hdom hae_bound
  rw [integral_mul_const, stripA_hs_integral.1] at hle
  exact ⟨hmem, hle⟩

private theorem stripAFun_integrable_ae (f : StripH) :
    ∀ᵐ u ∂Stripμ, Integrable (fun v => stripKernel u v * f v) Stripμ := by
  filter_upwards [stripA_hs_integral.2.prod_right_ae] with u hu
  have hk_meas : Measurable (fun v => stripKernel u v) :=
    stripKernel_measurable.comp (measurable_const.prodMk measurable_id)
  have hk_lp : MemLp (fun v => stripKernel u v) 2 Stripμ :=
    (memLp_two_iff_integrable_sq hk_meas.aestronglyMeasurable).mpr hu
  exact hk_lp.integrable_mul (Lp.memLp f)

def stripA : StripH →L[ℝ] StripH :=
  LinearMap.mkContinuous
    { toFun := fun f => (stripAFun_memLp_and_bound f).1.toLp (stripAFun f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(stripAFun_memLp_and_bound (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((stripAFun_memLp_and_bound f).1.toLp (stripAFun f))
            ((stripAFun_memLp_and_bound g).1.toLp (stripAFun g)),
          (stripAFun_memLp_and_bound f).1.coeFn_toLp,
          (stripAFun_memLp_and_bound g).1.coeFn_toLp,
          stripAFun_integrable_ae f, stripAFun_integrable_ae g] with u hfg hadd hf hg hif hig
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        unfold stripAFun
        have hcongr : (fun v => stripKernel u v * (f + g) v) =ᵐ[Stripμ]
            fun v => stripKernel u v * f v + stripKernel u v * g v := by
          filter_upwards [Lp.coeFn_add f g] with v hv
          rw [hv, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr, integral_add hif hig]
      map_smul' := fun c f => by
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(stripAFun_memLp_and_bound (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((stripAFun_memLp_and_bound f).1.toLp (stripAFun f)),
          (stripAFun_memLp_and_bound f).1.coeFn_toLp] with u hcf hsmul hf
        rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf]
        unfold stripAFun
        have hcongr : (fun v => stripKernel u v * (c • f) v) =ᵐ[Stripμ]
            fun v => c * (stripKernel u v * f v) := by
          filter_upwards [Lp.coeFn_smul c f] with v hv
          rw [hv, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul] }
    (Real.sqrt (703 / 17248140))
    fun f => by
      have hsq : ‖(stripAFun_memLp_and_bound f).1.toLp (stripAFun f)‖ ^ 2 ≤
          (Real.sqrt (703 / 17248140) * ‖f‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow,
          Real.sq_sqrt (by norm_num)]
        have heq : (∫ u, ⟪((stripAFun_memLp_and_bound f).1.toLp (stripAFun f)) u,
            ((stripAFun_memLp_and_bound f).1.toLp (stripAFun f)) u⟫ ∂Stripμ) =
            ∫ u, stripAFun f u ^ 2 ∂Stripμ := by
          refine integral_congr_ae ?_
          filter_upwards [(stripAFun_memLp_and_bound f).1.coeFn_toLp] with u hu
          simp only [RCLike.inner_apply, conj_trivial, hu, sq]
        rw [heq]
        exact (stripAFun_memLp_and_bound f).2
      exact le_of_sq_le_sq hsq (by positivity)

private theorem stripA_apply_eq (f : StripH) :
    stripA f = (stripAFun_memLp_and_bound f).1.toLp (stripAFun f) := rfl

def stripB : StripH →L[ℝ] StripH :=
  stripA - (2 : ℝ) • ContinuousLinearMap.smulRight (innerSL ℝ stripM) stripM

private theorem stripA_inner_eq (f g : StripH) :
    ⟪stripA f, g⟫ = ∫ p : ℝ × ℝ, f p.2 * stripKernel p.1 p.2 * g p.1 ∂(Stripμ.prod Stripμ) := by
  have hint_swap : Integrable (fun p : ℝ × ℝ => f p.2 * stripKernel p.1 p.2 * g p.1)
      (Stripμ.prod Stripμ) := by
    have h := (stripKernel_mul_integrable f g).swap
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [stripKernel_symm p.2 p.1]
  rw [integral_prod _ hint_swap, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(stripAFun_memLp_and_bound f).1.coeFn_toLp] with u hu
  rw [stripA_apply_eq]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hu]
  unfold stripAFun
  rw [← integral_const_mul]
  congr 1; funext v; ring

theorem stripA_symm (f g : StripH) : ⟪stripA f, g⟫ = ⟪f, stripA g⟫ := by
  rw [stripA_inner_eq f g, real_inner_comm (stripA g) f, stripA_inner_eq g f,
    ← integral_prod_swap]
  congr 1; funext p
  dsimp only [Function.comp_apply, Prod.swap]
  rw [stripKernel_symm p.2 p.1]
  ring

theorem stripB_symm (f g : StripH) : ⟪stripB f, g⟫ = ⟪f, stripB g⟫ := by
  have hB (x : StripH) : stripB x = stripA x - (2 : ℝ) • (⟪stripM, x⟫ • stripM) := by
    unfold stripB; rfl
  rw [hB f, hB g, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right,
    stripA_symm f g, real_inner_comm stripM f]
  ring

theorem stripA_pos (f : StripH) : 0 ≤ ⟪f, stripA f⟫ := by
  rw [real_inner_comm, stripA_inner_eq f f]
  let φ : ℝ → ℝ → ℝ := fun a u => Real.sqrt (stripNu u) * max (a - u) 0
  have hφ_meas : Measurable (fun q : ℝ × ℝ => φ q.1 q.2) := by
    unfold φ stripNu; fun_prop
  have hF_meas : Measurable (fun t : ℝ × (ℝ × ℝ) =>
      3 * Real.exp (-3 * t.1) * φ t.1 t.2.1 * φ t.1 t.2.2) := by
    have h1 : Measurable (fun t : ℝ × (ℝ × ℝ) => 3 * Real.exp (-3 * t.1)) := by fun_prop
    have h2 : Measurable (fun t : ℝ × (ℝ × ℝ) => φ t.1 t.2.1) :=
      hφ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h3 : Measurable (fun t : ℝ × (ℝ × ℝ) => φ t.1 t.2.2) :=
      hφ_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact (h1.mul h2).mul h3
  have hgram_pair : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ),
      (∫ a, 3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 ∂Stripμ) = stripKernel p.1 p.2 := by
    have hpos1 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), 0 < p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioi)
    have hpos2 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), 0 < p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos1, hpos2] with p hp1 hp2
    have heq : (fun a => 3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2) = fun a =>
        (Real.sqrt (stripNu p.1) * Real.sqrt (stripNu p.2)) *
        (3 * Real.exp (-3 * a) * max (a - p.1) 0 * max (a - p.2) 0) := by
      funext a; unfold φ; ring
    rw [heq, integral_const_mul, ← joint_eq_gram (le_max_of_le_left hp1.le)]
    unfold stripKernel; ring
  have hprod_int : Integrable (fun t : ℝ × (ℝ × ℝ) =>
      3 * Real.exp (-3 * t.1) * φ t.1 t.2.1 * φ t.1 t.2.2 * f t.2.2 * f t.2.1)
      (Stripμ.prod (Stripμ.prod Stripμ)) := by
    have hae_meas : AEStronglyMeasurable (fun t : ℝ × (ℝ × ℝ) =>
        3 * Real.exp (-3 * t.1) * φ t.1 t.2.1 * φ t.1 t.2.2 * f t.2.2 * f t.2.1)
        (Stripμ.prod (Stripμ.prod Stripμ)) :=
      ((hF_meas.aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable f).comp_snd).comp_snd)).mul
        (((Lp.aestronglyMeasurable f).comp_fst).comp_snd))
    refine ⟨hae_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun t : ℝ × (ℝ × ℝ) =>
        ‖3 * Real.exp (-3 * t.1) * φ t.1 t.2.1 * φ t.1 t.2.2 * f t.2.2 * f t.2.1‖ₑ) =
        fun t => ENNReal.ofReal (3 * Real.exp (-3 * t.1) * φ t.1 t.2.1 * φ t.1 t.2.2 *
          |f t.2.2| * |f t.2.1|) := by
      funext t
      have hnn : 0 ≤ 3 * Real.exp (-3 * t.1) * φ t.1 t.2.1 * φ t.1 t.2.2 := by
        unfold φ; positivity
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
    have hae_m : AEMeasurable (fun t : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (3 * Real.exp (-3 * t.1) * φ t.1 t.2.1 * φ t.1 t.2.2 *
          |f t.2.2| * |f t.2.1|)) (Stripμ.prod (Stripμ.prod Stripμ)) := by
      rw [← hnorm]
      exact hae_meas.eNorm
    rw [hnorm]
    rw [lintegral_prod_symm _ hae_m]
    have hinner : (fun p : ℝ × ℝ =>
        ∫⁻ a, ENNReal.ofReal (3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 * |f p.2| * |f p.1|) ∂Stripμ)
        =ᵐ[Stripμ.prod Stripμ]
        fun p : ℝ × ℝ => ENNReal.ofReal (stripKernel p.1 p.2 * |f p.2| * |f p.1|) := by
      have hpos1 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), 0 < p.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioi)
      have hpos2 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), 0 < p.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hpos1, hpos2, hgram_pair] with p hp1 hp2 hgp

      have hint_a : Integrable (fun a => 3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2) Stripμ := by
        have hsub_le : ∀ a ∈ Set.Ioi (0 : ℝ),
            0 ≤ 3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 ∧
            3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 ≤
              (3 * Real.sqrt (stripNu p.1) * Real.sqrt (stripNu p.2)) * (a ^ 2 * Real.exp (-3 * a)) := by
          intro a ha
          have ha0 : 0 < a := ha
          have h1 : max (a - p.1) 0 ≤ a := max_le (by linarith) ha0.le
          have h2 : max (a - p.2) 0 ≤ a := max_le (by linarith) ha0.le
          unfold φ
          refine ⟨by positivity, ?_⟩
          have hprod_le : max (a - p.1) 0 * max (a - p.2) 0 ≤ a ^ 2 := by
            rw [sq]; exact mul_le_mul h1 h2 (le_max_right _ _) ha0.le
          have hc : 0 ≤ 3 * Real.exp (-3 * a) * Real.sqrt (stripNu p.1) * Real.sqrt (stripNu p.2) := by
            positivity
          calc
            3 * Real.exp (-3 * a) * (Real.sqrt (stripNu p.1) * max (a - p.1) 0) *
                (Real.sqrt (stripNu p.2) * max (a - p.2) 0)
              = (3 * Real.exp (-3 * a) * Real.sqrt (stripNu p.1) * Real.sqrt (stripNu p.2)) *
                  (max (a - p.1) 0 * max (a - p.2) 0) := by ring
            _ ≤ (3 * Real.exp (-3 * a) * Real.sqrt (stripNu p.1) * Real.sqrt (stripNu p.2)) *
                  a ^ 2 := mul_le_mul_of_nonneg_left hprod_le hc
            _ = _ := by ring
        refine ((int_Ioi_sq_exp (α := 3) (by norm_num)).2.const_mul
          (3 * Real.sqrt (stripNu p.1) * Real.sqrt (stripNu p.2))).mono'
          (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
        rw [Real.norm_of_nonneg (hsub_le a ha).1]
        exact (hsub_le a ha).2
      have hint_mul : Integrable (fun a =>
          3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 * |f p.2| * |f p.1|) Stripμ :=
        (hint_a.mul_const |f p.2|).mul_const |f p.1|
      rw [← ofReal_integral_eq_lintegral_ofReal hint_mul (ae_of_all _ fun a => by unfold φ; positivity),
        integral_mul_const, integral_mul_const, hgp]
    rw [lintegral_congr_ae hinner]
    have hfin := (stripKernel_mul_integrable f f).2
    rw [HasFiniteIntegral] at hfin
    have heq_norm : (fun p : ℝ × ℝ => ENNReal.ofReal (stripKernel p.1 p.2 * |f p.2| * |f p.1|)) =
        fun p => ‖f p.1 * stripKernel p.1 p.2 * f p.2‖ₑ := by
      funext p
      rw [Real.eNorm_eq_ofReal_abs]
      congr 1
      rw [abs_mul, abs_mul, abs_of_nonneg (stripKernel_nonneg p.1 p.2)]
      ring
    rw [heq_norm]
    exact hfin

  have hlhs : (∫ p : ℝ × ℝ, f p.2 * stripKernel p.1 p.2 * f p.1 ∂(Stripμ.prod Stripμ)) =
      ∫ p : ℝ × ℝ, ∫ a, 3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 * f p.2 * f p.1 ∂Stripμ
        ∂(Stripμ.prod Stripμ) := by
    refine integral_congr_ae ?_
    filter_upwards [hgram_pair] with p hp
    rw [integral_mul_const, integral_mul_const, hp]
    ring
  have hprod_uncurry : Integrable (Function.uncurry fun (p : ℝ × ℝ) (a : ℝ) =>
      3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 * f p.2 * f p.1)
      ((Stripμ.prod Stripμ).prod Stripμ) := hprod_int.swap
  rw [hlhs, integral_integral_swap hprod_uncurry]
  refine integral_nonneg fun a => ?_
  have hfactor : (fun p : ℝ × ℝ =>
      3 * Real.exp (-3 * a) * φ a p.1 * φ a p.2 * f p.2 * f p.1) =
      fun p => (3 * Real.exp (-3 * a)) * ((φ a p.1 * f p.1) * (φ a p.2 * f p.2)) := by
    funext p; ring
  rw [hfactor, integral_const_mul,
    integral_prod_mul (f := fun u => φ a u * f u) (g := fun v => φ a v * f v)]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

theorem stripA_apply_stripM : stripA stripM = stripAm := by
  apply Lp.ext
  filter_upwards [(stripAFun_memLp_and_bound stripM).1.coeFn_toLp,
    stripAmFun_memLp.coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with u hu ham hu0
  rw [stripA_apply_eq]
  change ((stripAFun_memLp_and_bound stripM).1.toLp (stripAFun stripM)) u =
    (stripAmFun_memLp.toLp stripAmFun) u
  rw [hu, ham]
  unfold stripAFun stripAmFun
  have hcongr : (fun v => stripKernel u v * stripM v) =ᵐ[Stripμ]
      fun v => Real.sqrt (stripNu u) * (joint u v * hinge v * stripNu v) := by
    filter_upwards [stripMFun_memLp.coeFn_toLp] with v hv
    change stripKernel u v * (stripMFun_memLp.toLp stripMFun) v = _
    rw [hv]
    unfold stripKernel stripMFun
    have hsq : Real.sqrt (stripNu v) * Real.sqrt (stripNu v) = stripNu v :=
      Real.mul_self_sqrt (stripNu_pos v).le
    calc
      Real.sqrt (stripNu u) * joint u v * Real.sqrt (stripNu v) * (Real.sqrt (stripNu v) * hinge v)
        = Real.sqrt (stripNu u) * (joint u v * hinge v * (Real.sqrt (stripNu v) * Real.sqrt (stripNu v))) := by
          ring
      _ = Real.sqrt (stripNu u) * (joint u v * hinge v * stripNu v) := by rw [hsq]
  rw [integral_congr_ae hcongr, integral_const_mul, (strip_Am_pointwise hu0.le).1]

theorem strip_c1 : 2 * moment stripA stripM 0 = 1 / 351 := by
  unfold moment
  rw [Function.iterate_zero_apply, L2.inner_def]
  have hcongr : (fun u => ⟪stripM u, stripM u⟫) =ᵐ[Stripμ] fun u => stripMFun u ^ 2 := by
    filter_upwards [stripMFun_memLp.coeFn_toLp] with u hu
    simp only [RCLike.inner_apply, conj_trivial, sq]
    change (stripMFun_memLp.toLp stripMFun) u * (stripMFun_memLp.toLp stripMFun) u = _
    rw [hu]
  rw [integral_congr_ae hcongr]
  exact strip_c1_integral.1

theorem strip_c2 : 2 * moment stripA stripM 1 = 4909 / 315394560 := by
  unfold moment
  rw [Function.iterate_one, stripA_apply_stripM, L2.inner_def]
  have hcongr : (fun u => ⟪stripM u, stripAm u⟫) =ᵐ[Stripμ] fun u => stripMFun u * stripAmFun u := by
    filter_upwards [stripMFun_memLp.coeFn_toLp, stripAmFun_memLp.coeFn_toLp] with u hm ham
    simp only [RCLike.inner_apply, conj_trivial]
    change (stripAmFun_memLp.toLp stripAmFun) u * (stripMFun_memLp.toLp stripMFun) u = _
    rw [hm, ham, mul_comm]
  rw [integral_congr_ae hcongr]
  exact strip_c2_integral.1

theorem strip_c3 : 2 * moment stripA stripM 2 = 41237423 / 430021558886400 := by
  unfold moment
  rw [Function.iterate_succ_apply' stripA 1 stripM, Function.iterate_one,
    ← stripA_symm stripM (stripA stripM), stripA_apply_stripM, L2.inner_def]
  have hcongr : (fun u => ⟪stripAm u, stripAm u⟫) =ᵐ[Stripμ] fun u => stripAmFun u ^ 2 := by
    filter_upwards [stripAmFun_memLp.coeFn_toLp] with u ham
    simp only [RCLike.inner_apply, conj_trivial, sq]
    change (stripAmFun_memLp.toLp stripAmFun) u * (stripAmFun_memLp.toLp stripAmFun) u = _
    rw [ham]
  rw [integral_congr_ae hcongr]
  exact strip_c3_integral.1

theorem strip_h3 : 2 * moment stripB stripM 2 = 117397127 / 3870194029977600 := by
  have hnormM : 2 * ‖stripM‖ ^ 2 = 1 / 351 := by
    have h := strip_c1
    unfold moment at h
    rw [Function.iterate_zero_apply, real_inner_self_eq_norm_sq] at h
    exact h
  have hMA : 2 * ⟪stripM, stripA stripM⟫ = 4909 / 315394560 := by
    simpa [moment] using strip_c2
  have hAA : 2 * ‖stripA stripM‖ ^ 2 = 41237423 / 430021558886400 := by
    have h := strip_c3
    unfold moment at h
    rw [Function.iterate_succ_apply' stripA 1 stripM, Function.iterate_one,
      ← stripA_symm stripM (stripA stripM), real_inner_self_eq_norm_sq] at h
    exact h
  unfold moment
  rw [Function.iterate_succ_apply' stripB 1 stripM, Function.iterate_one,
    ← stripB_symm stripM (stripB stripM), real_inner_self_eq_norm_sq]
  have hBM : stripB stripM = stripA stripM - (2 * ‖stripM‖ ^ 2) • stripM := by
    change stripA stripM - (2 : ℝ) • (⟪stripM, stripM⟫ • stripM) = _
    rw [real_inner_self_eq_norm_sq, smul_smul]
  rw [hBM, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    mul_pow, sq_abs]
  have h1 : ‖stripM‖ ^ 2 = 1 / 702 := by linarith
  have h2 : ⟪stripA stripM, stripM⟫ = 4909 / 630789120 := by
    rw [real_inner_comm]; linarith
  have h3 : ‖stripA stripM‖ ^ 2 = 41237423 / 860043117772800 := by linarith
  rw [h1, h2, h3]
  norm_num

theorem stripB_norm_sq : ‖stripB‖ ^ 2 ≤ 19589 / 1103880960 := by
  let KB : ℝ → ℝ → ℝ := fun u v => stripKernel u v - 2 * stripMFun u * stripMFun v
  have hM_meas : Measurable stripMFun := by
    unfold stripMFun stripNu hinge
    fun_prop
  have hKB_meas : Measurable (fun p : ℝ × ℝ => KB p.1 p.2) :=
    stripKernel_measurable.sub
      ((measurable_const.mul (hM_meas.comp measurable_fst)).mul (hM_meas.comp measurable_snd))

  have hKB_sq_eq : (fun p : ℝ × ℝ => KB p.1 p.2 ^ 2) = fun p =>
      stripKernel p.1 p.2 ^ 2 -
      4 * (stripMFun p.1 * stripKernel p.1 p.2 * stripMFun p.2) +
      4 * (stripMFun p.1 ^ 2 * stripMFun p.2 ^ 2) := by
    funext p; unfold KB; ring
  have hcross_int : Integrable (fun p : ℝ × ℝ => stripMFun p.1 * stripKernel p.1 p.2 * stripMFun p.2)
      (Stripμ.prod Stripμ) := by
    refine (stripKernel_mul_integrable stripM stripM).congr ?_
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), stripM p.1 = stripMFun p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst stripMFun_memLp.coeFn_toLp
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), stripM p.2 = stripMFun p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd stripMFun_memLp.coeFn_toLp
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  have hcross_val : (∫ p : ℝ × ℝ, stripMFun p.1 * stripKernel p.1 p.2 * stripMFun p.2 ∂(Stripμ.prod Stripμ)) =
      4909 / 630789120 := by
    have h1 : (∫ p : ℝ × ℝ, stripMFun p.1 * stripKernel p.1 p.2 * stripMFun p.2 ∂(Stripμ.prod Stripμ)) =
        ⟪stripA stripM, stripM⟫ := by
      rw [stripA_inner_eq stripM stripM]
      refine integral_congr_ae ?_
      have ha1 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), stripM p.1 = stripMFun p.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst stripMFun_memLp.coeFn_toLp
      have ha2 : ∀ᵐ p : ℝ × ℝ ∂(Stripμ.prod Stripμ), stripM p.2 = stripMFun p.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd stripMFun_memLp.coeFn_toLp
      filter_upwards [ha1, ha2] with p hp1 hp2
      rw [hp1, hp2]; ring
    rw [h1, real_inner_comm]
    have hc2 := strip_c2
    unfold moment at hc2
    rw [Function.iterate_one] at hc2
    linarith
  have hrank1_int : Integrable (fun p : ℝ × ℝ => stripMFun p.1 ^ 2 * stripMFun p.2 ^ 2)
      (Stripμ.prod Stripμ) :=
    strip_c1_integral.2.mul_prod strip_c1_integral.2
  have hrank1_val : (∫ p : ℝ × ℝ, stripMFun p.1 ^ 2 * stripMFun p.2 ^ 2 ∂(Stripμ.prod Stripμ)) =
      (1 / 702 : ℝ) ^ 2 := by
    rw [integral_prod_mul (f := fun u => stripMFun u ^ 2) (g := fun v => stripMFun v ^ 2)]
    have h1 : (∫ u in Set.Ioi (0 : ℝ), stripMFun u ^ 2) = 1 / 702 := by
      linarith [strip_c1_integral.1]
    rw [h1, sq]
  have hKB_sq_int : Integrable (fun p : ℝ × ℝ => KB p.1 p.2 ^ 2) (Stripμ.prod Stripμ) := by
    rw [hKB_sq_eq]
    exact (stripA_hs_integral.2.sub (hcross_int.const_mul 4)).add (hrank1_int.const_mul 4)
  have hKB_hs_val : (∫ u, ∫ v, KB u v ^ 2 ∂Stripμ ∂Stripμ) = 19589 / 1103880960 := by
    rw [← integral_prod _ hKB_sq_int, hKB_sq_eq]
    have hsub_int : Integrable (fun p : ℝ × ℝ =>
        stripKernel p.1 p.2 ^ 2 - 4 * (stripMFun p.1 * stripKernel p.1 p.2 * stripMFun p.2))
        (Stripμ.prod Stripμ) :=
      stripA_hs_integral.2.sub (hcross_int.const_mul 4)
    rw [integral_add hsub_int (hrank1_int.const_mul 4),
      integral_sub stripA_hs_integral.2 (hcross_int.const_mul 4),
      integral_const_mul, integral_const_mul,
      integral_prod _ stripA_hs_integral.2, stripA_hs_integral.1, hcross_val, hrank1_val]
    norm_num

  have hop : ‖stripB‖ ≤ Real.sqrt (19589 / 1103880960) := by
    refine ContinuousLinearMap.opNorm_le_bound stripB (Real.sqrt_nonneg _) fun f => ?_
    have hae_KB : ∀ᵐ u ∂Stripμ, Integrable (fun v => KB u v ^ 2) Stripμ :=
      hKB_sq_int.prod_right_ae
    have hBf_eq : stripB f = stripA f - (2 * ⟪stripM, f⟫) • stripM := by
      change stripA f - (2 : ℝ) • (⟪stripM, f⟫ • stripM) = _
      rw [smul_smul]
    have hae_Bf : ∀ᵐ u ∂Stripμ, (stripB f) u = ∫ v, KB u v * f v ∂Stripμ := by
      filter_upwards [(stripAFun_memLp_and_bound f).1.coeFn_toLp,
        stripMFun_memLp.coeFn_toLp,
        Lp.coeFn_sub (stripA f) ((2 * ⟪stripM, f⟫) • stripM),
        Lp.coeFn_smul (2 * ⟪stripM, f⟫) stripM,
        stripAFun_integrable_ae f] with u hAf hm hsub hsmul hif
      rw [hBf_eq, hsub, Pi.sub_apply, stripA_apply_eq, hAf, hsmul, Pi.smul_apply, smul_eq_mul]
      change stripAFun f u - 2 * ⟪stripM, f⟫ * (stripMFun_memLp.toLp stripMFun) u = _
      rw [hm]
      unfold stripAFun KB
      have hmf_int : Integrable (fun v => 2 * stripMFun u * stripMFun v * f v) Stripμ := by
        have h1 : Integrable (fun v => stripMFun v * f v) Stripμ :=
          stripMFun_memLp.integrable_mul (Lp.memLp f)
        convert h1.const_mul (2 * stripMFun u) using 1
        funext v; ring
      have hinner_m : ⟪stripM, f⟫ = ∫ v, stripMFun v * f v ∂Stripμ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [stripMFun_memLp.coeFn_toLp] with v hv
        simp only [RCLike.inner_apply, conj_trivial]
        change f v * (stripMFun_memLp.toLp stripMFun) v = _
        rw [hv, mul_comm]
      have hsub_fn : (fun v => (stripKernel u v - 2 * stripMFun u * stripMFun v) * f v) =
          fun v => stripKernel u v * f v - 2 * stripMFun u * stripMFun v * f v := by
        funext v; ring
      rw [hsub_fn, integral_sub hif hmf_int, hinner_m, ← integral_const_mul, ← integral_mul_const]
      congr 1; congr 1; funext v; ring
    have hae_sq : ∀ᵐ u ∂Stripμ,
        ((stripB f) u) ^ 2 ≤ (∫ v, KB u v ^ 2 ∂Stripμ) * ‖f‖ ^ 2 := by
      filter_upwards [hae_KB, hae_Bf] with u hu hBf
      have hk_meas : Measurable (fun v => KB u v) :=
        hKB_meas.comp (measurable_const.prodMk measurable_id)
      have hk_lp : MemLp (fun v => KB u v) 2 Stripμ :=
        (memLp_two_iff_integrable_sq hk_meas.aestronglyMeasurable).mpr hu
      let ku : StripH := hk_lp.toLp (fun v => KB u v)
      have hinner : (stripB f) u = ⟪ku, f⟫ := by
        rw [hBf, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hk_lp.coeFn_toLp] with v hv
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [ku]
        rw [hv, mul_comm]
      have hknorm : ‖ku‖ ^ 2 = ∫ v, KB u v ^ 2 ∂Stripμ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hk_lp.coeFn_toLp] with v hv
        simp only [RCLike.inner_apply, conj_trivial, sq]
        dsimp only [ku]
        rw [hv]
      have hcs : |(stripB f) u| ≤ ‖ku‖ * ‖f‖ := by
        rw [hinner]; exact abs_real_inner_le_norm ku f
      have hsq : ((stripB f) u) ^ 2 ≤ (‖ku‖ * ‖f‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [mul_pow, hknorm] at hsq
      exact hsq
    have hnorm_eq : ‖stripB f‖ ^ 2 = ∫ u, ((stripB f) u) ^ 2 ∂Stripμ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; funext u
      simp only [RCLike.inner_apply, conj_trivial, sq]
    have hBf_sq_int : Integrable (fun u => ((stripB f) u) ^ 2) Stripμ :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (stripB f))).mp (Lp.memLp (stripB f))
    have hdom : Integrable (fun u => (∫ v, KB u v ^ 2 ∂Stripμ) * ‖f‖ ^ 2) Stripμ :=
      hKB_sq_int.integral_prod_left.mul_const (‖f‖ ^ 2)
    have hle : ‖stripB f‖ ^ 2 ≤ (Real.sqrt (19589 / 1103880960) * ‖f‖) ^ 2 := by
      rw [hnorm_eq, mul_pow, Real.sq_sqrt (by norm_num)]
      calc
        ∫ u, ((stripB f) u) ^ 2 ∂Stripμ
          ≤ ∫ u, (∫ v, KB u v ^ 2 ∂Stripμ) * ‖f‖ ^ 2 ∂Stripμ :=
            integral_mono_ae hBf_sq_int hdom hae_sq
        _ = (∫ u, ∫ v, KB u v ^ 2 ∂Stripμ ∂Stripμ) * ‖f‖ ^ 2 := integral_mul_const _ _
        _ = (19589 / 1103880960) * ‖f‖ ^ 2 := by rw [hKB_hs_val]
    exact le_of_sq_le_sq hle (by positivity)
  calc
    ‖stripB‖ ^ 2 ≤ (Real.sqrt (19589 / 1103880960)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = 19589 / 1103880960 := Real.sq_sqrt (by norm_num)

theorem strip_attenuation_unconditional (n : ℕ) :
    |moment stripB stripM (n + 2)| ≤ (1 / 3) * (7 / 10) ^ n * moment stripA stripM (n + 2) :=
  attenuation stripA_symm stripA_pos stripB_symm stripM strip_c2 strip_c3 strip_h3 stripB_norm_sq n

end Gromov.Quantum.Interactions
