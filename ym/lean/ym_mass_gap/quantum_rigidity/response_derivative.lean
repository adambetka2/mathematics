module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional score identities at fixed pins

For stress-response.md (1) take μ to be the conditional law of one
near slice at the base endpoint. Vary that endpoint along one coordinate.
The two near slices have product law μ × μ, and A is the conditional
mark given the positive near slice and the antipodal pin. All measures
here are held fixed while differentiating.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
open scoped Topology
namespace YMMassGap.ResponseDerivative

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

variable [SecondCountableTopology X]

private theorem diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : ℝ → X → E) (cf : Continuous (Function.uncurry f))
    (cg : Continuous (Function.uncurry g))
    (h : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g 0 x ∂μ) 0 := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn cg.continuousOn
  have ct (t : ℝ) : Continuous (f t) := cf.comp (continuous_const.prodMk continuous_id)
  have cd : Continuous (g 0) := cg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t => (ct t).aestronglyMeasurable)
    ((ct 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    cd.aestronglyMeasurable
    (Eventually.of_forall fun x t ht => hC (t,x) ⟨ht,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun x t _ => h t x)).2



theorem covariance (g h : X → ℝ) (cg : Continuous g) (ch : Continuous h) :
    (∫ p : X × X, (g p.1-g p.2)*(h p.1-h p.2) ∂μ.prod μ) =
    2 * ((∫ x, g x*h x ∂μ) - (∫ x, g x ∂μ)*(∫ x, h x ∂μ)) := by
  have ci {f : X × X → ℝ} (hf : Continuous f) : Integrable f (μ.prod μ) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)), integral_sub (ci (by fun_prop))
    (ci (by fun_prop)), integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
    integral_prod_mul g h]
  rw [integral_fun_fst (fun x => g x * h x), integral_fun_snd (fun x => g x * h x),
    ← integral_prod_swap (fun p : X × X => g p.2 * h p.1)]
  dsimp only [Prod.swap]
  rw [integral_prod_mul g h,
    probReal_univ, one_smul]
  ring

theorem response (K D : ℝ → X → ℝ) (A : X → ℂ)
    (ck : Continuous (Function.uncurry K)) (cd : Continuous (Function.uncurry D))
    (ca : Continuous A) (pos : ∀ x, 0 < K 0 x)
    (der : ∀ t x, HasDerivAt (fun s => K s x) (D t x) t) :
    let R := fun t x => K t x / K 0 x
    let G := fun x => D 0 x / K 0 x
    HasDerivAt (fun t => (∫ x, R t x ∂μ)⁻¹ • (∫ x, R t x • A x ∂μ))
      (∫ p : X × X, (G p.1-G p.2) • A p.1 ∂μ.prod μ) 0 := by
  let R := fun t x => K t x / K 0 x
  let L := fun t x => D t x / K 0 x
  have k : Continuous (K 0) := ck.comp (continuous_const.prodMk continuous_id)
  have cr : Continuous (Function.uncurry R) :=
    ck.div (k.comp continuous_snd) (fun p => (pos p.2).ne')
  have cl : Continuous (Function.uncurry L) :=
    cd.div (k.comp continuous_snd) (fun p => (pos p.2).ne')
  have dr (t : ℝ) (x : X) : HasDerivAt (fun s => R s x) (L t x) t :=
    (der t x).div_const _
  have d := diff μ R L cr cl dr
  have dn := diff μ (fun t x => R t x • A x) (fun t x => L t x • A x)
    (cr.smul (ca.comp continuous_snd)) (cl.smul (ca.comp continuous_snd))
    (fun t x => (dr t x).smul_const _)
  have base (x : X) : R 0 x = 1 := div_self (pos x).ne'
  have e : (∫ x, R 0 x ∂μ) = 1 := by simp [base]
  have z := (d.inv (by rw [e]; exact one_ne_zero)).smul dn
  have l : Continuous (L 0) := cl.comp (continuous_const.prodMk continuous_id)
  change HasDerivAt (fun t => (∫ x, R t x ∂μ)⁻¹ • (∫ x, R t x • A x ∂μ))
    (∫ p : X × X, (L 0 p.1-L 0 p.2) • A p.1 ∂μ.prod μ) 0
  simp [base, ← sub_eq_add_neg] at z
  have ci {f : X × X → ℂ} (hf : Continuous f) : Integrable f (μ.prod μ) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [sub_smul]
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop))]
  rw [integral_fun_fst (fun x => L 0 x • A x), probReal_univ, one_smul,
    ← integral_prod_swap (fun p : X × X => L 0 p.2 • A p.1)]
  dsimp only [Prod.swap]
  rw [integral_prod_smul (L 0) A]
  exact z

/-- The derivative of the logarithmic open-slab partition function
is the conditional mean of minus the action derivative. Apply once
on each side and subtract, keeping the exterior frozen. -/
theorem slab (V D : ℝ → X → ℝ)
    (cv : Continuous (Function.uncurry V)) (cd : Continuous (Function.uncurry D))
    (der : ∀ t x, HasDerivAt (fun s => V s x) (D t x) t) :
    HasDerivAt (fun t => log (∫ x, exp (-V t x) ∂μ))
      ((∫ x, exp (-V 0 x) * (-D 0 x) ∂μ) / ∫ x, exp (-V 0 x) ∂μ) 0 := by
  have h := diff μ (fun t x => exp (-V t x)) (fun t x => exp (-V t x) * (-D t x))
    cv.neg.rexp (cv.neg.rexp.mul cd.neg) (fun t x => (der t x).neg.exp)
  have hc : Continuous (V 0) := cv.comp (continuous_const.prodMk continuous_id)
  have pos : 0 < ∫ x, exp (-V 0 x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (f := fun x => exp (-V 0 x)) (fun _ => (exp_pos _).le)
      (hc.neg.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))]
    have e : Function.support (fun x => exp (-V 0 x)) = univ :=
      Set.eq_univ_of_forall fun x => (exp_pos _).ne'
    rw [e, measure_univ]
    exact zero_lt_one
  exact h.log pos.ne'

omit [SecondCountableTopology X] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem normalize (K D b : X → ℝ) (a da : ℝ) (ha : 0 < a) (hb : ∀ x, 0 < b x)
    (hk : ∀ x, 0 < K x) (x y : X) :
    ((da*K x + a*D x)*b x)/(a*K x*b x) -
    ((da*K y + a*D y)*b y)/(a*K y*b y) = D x/K x - D y/K y := by
  have bx := hb x
  have by' := hb y
  have kx := hk x
  have ky := hk y
  field_simp
  ring

end YMMassGap.ResponseDerivative
