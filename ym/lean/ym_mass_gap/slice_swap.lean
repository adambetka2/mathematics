module

public import gromov.quantum.thermal_scale.integral

/-! Estimates for deciding whether the next two slices have been exchanged.
The exponential Wilson estimate in notes/wightman/slice-swap.md is a paper
argument. Here we prove the implications for continuous transition densities
on compact spaces, with no bound on the size of a normalized probe. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Filter Gromov.Quantum.ThermalScale

namespace YMMassGap.SliceSwap

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]

/-- The probability density of the next slice relative to ν is v(x,y)^2. -/
structure Rows (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] (ν : Measure Y) where
  v : C(X × Y, ℝ)
  nonneg (x : X) (y : Y) : 0 ≤ v (x,y)
  norm (x : X) : (∫ y, v (x,y) * v (x,y) ∂ν) = 1

variable {ν : Measure Y} [IsProbabilityMeasure ν] (P : Rows X Y ν)
  (μ : Measure X) [IsProbabilityMeasure μ]

def pair (x z : X) (t : Y × Y) := P.v (x,t.1) * P.v (z,t.2)

def twin (x : X) (t : Y × Y) := pair P x x t

def kernel (x z : X) := ∫ t, twin P x t * twin P z t ∂ν.prod ν

def common (x z : X) := ∫ y, min (P.v (x,y)^2) (P.v (z,y)^2) ∂ν

def tilt (s : C((X × X) × (Y × Y), ℝ)) (x z : X) :=
  ∫ t, (pair P x z t)^2 * exp (-s ((x,z),t)) ∂ν.prod ν

def cost (s : C((X × X) × (Y × Y), ℝ)) :=
  ∫ x, ∫ z, tilt P s x z ∂μ ∂μ

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem kcont : Continuous (fun p : X × X => kernel P p.1 p.2) := by
  apply cp
  unfold twin pair
  fun_prop

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem tcont (s : C((X × X) × (Y × Y), ℝ)) :
    Continuous (fun p : X × X => tilt P s p.1 p.2) := by
  apply cp
  unfold pair
  fun_prop

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
    [CompactSpace Y] [BorelSpace Y] in
/-- The integral is the squared affinity of the two predicted laws. -/
theorem kernel_eq (x z : X) :
    kernel P x z = (∫ y, P.v (x,y) * P.v (z,y) ∂ν)^2 := by
  rw [sq, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold twin pair
  ring

private theorem am (a b s : ℝ) :
    2*(a*b) ≤ a^2*exp (-s) + b^2*exp s := by
  apply (mul_le_mul_iff_right₀ (exp_pos s)).mp
  have h : exp s * (a^2 * exp (-s)) = a^2 := by
    rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [mul_add, h]
  nlinarith only [sq_nonneg (a - b * exp s)]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
/-- A score reversing sign under interchange of the two outputs
bounds the mean overlap of the two possible assignments. -/
theorem swap_test (s : C((X × X) × (Y × Y), ℝ))
    (flip : ∀ x z y w, s ((x,z),(w,y)) = -s ((x,z),(y,w))) (x z : X) :
    kernel P x z ≤ tilt P s x z := by
  let f := fun t : Y × Y => pair P x z t ^ 2 * exp (-s ((x,z),t))
  have cf : Continuous f := by unfold f pair; fun_prop
  have cg : Continuous (fun t => twin P x t * twin P z t) := by unfold twin pair; fun_prop
  have h : (∫ t, 2 * (twin P x t * twin P z t) ∂ν.prod ν) ≤
      ∫ t, f t + f t.swap ∂ν.prod ν := by
    refine integral_mono (ci (continuous_const.mul cg))
      (ci (cf.add (cf.comp continuous_swap))) (fun t => ?_)
    change 2 * (twin P x t * twin P z t) ≤ f t + f t.swap
    have e : twin P x t * twin P z t = pair P x z t * pair P x z t.swap := by
      unfold twin pair; dsimp; ring
    rw [e]
    rcases t with ⟨y,w⟩
    unfold f
    simp only [Prod.swap_prod_mk, flip x z y w, neg_neg]
    exact am _ _ _
  rw [integral_const_mul, integral_add (g:=fun t : Y × Y => f t.swap) (ci cf) (ci (by fun_prop)),
    integral_prod_swap] at h
  change 2 * kernel P x z ≤ tilt P s x z + tilt P s x z at h
  linarith


private def avg (t : Y × Y) := ∫ x, twin P x t ∂μ

omit [SecondCountableTopology X] [BorelSpace Y] [SecondCountableTopology Y]
    [IsProbabilityMeasure ν] in
private theorem avg_cont : Continuous (avg P μ) := by
  apply cp
  unfold twin pair
  fun_prop

private theorem gram_mean (g : Y × Y → ℝ) (hg : Continuous g) :
    (∫ t, g t * avg P μ t ∂ν.prod ν) =
      ∫ x, ∫ t, g t * twin P x t ∂ν.prod ν ∂μ := by
  unfold avg
  simp_rw [← integral_const_mul]
  have h : Continuous (fun p : (Y × Y) × X => g p.1 * twin P p.2 p.1) := by
    unfold twin pair
    fun_prop
  exact integral_integral_swap (ci h)

private theorem gram_total :
    (∫ t, avg P μ t * avg P μ t ∂ν.prod ν) =
      ∫ x, ∫ z, kernel P x z ∂μ ∂μ := by
  rw [gram_mean P μ _ (avg_cont P μ)]
  apply integral_congr_ae
  filter_upwards with x
  unfold kernel
  rw [← gram_mean P μ (twin P x) (by unfold twin pair; fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem row_sq (s : C((X × X) × (Y × Y), ℝ))
    (flip : ∀ x z y w, s ((x,z),(w,y)) = -s ((x,z),(y,w))) (x : X) :
    (∫ z, kernel P x z ∂μ)^2 ≤ cost P μ s := by
  have ct : Continuous (twin P x) := by unfold twin pair; fun_prop
  have norm : (∫ t, twin P x t * twin P x t ∂ν.prod ν) = 1 := by
    change kernel P x x = 1
    rw [kernel_eq,P.norm,one_pow]
  have h := gram_bound (μ:=ν.prod ν) ct (avg_cont P μ) (by rw [norm]; norm_num)
  rw [norm, one_mul, gram_mean P μ _ ct, gram_total] at h
  apply h.trans
  have ka : Continuous fun x => ∫ z, kernel P x z ∂μ := cp (kcont P)
  have ta : Continuous fun x => ∫ z, tilt P s x z ∂μ := cp (tcont P s)
  apply integral_mono (ci ka) (ci ta)
  intro z
  exact integral_mono (ci ((kcont P).comp (continuous_const.prodMk continuous_id)))
    (ci ((tcont P s).comp (continuous_const.prodMk continuous_id))) (swap_test P s flip z)


omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem common_sq (x z : X) : common P x z ^ 2 ≤ kernel P x z := by
  rw [kernel_eq]
  have hz : 0 ≤ common P x z :=
    integral_nonneg fun _ => le_min (sq_nonneg _) (sq_nonneg _)
  apply pow_le_pow_left₀ hz _ 2
  unfold common
  refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
  intro y
  change min (P.v (x,y)^2) (P.v (z,y)^2) ≤ P.v (x,y) * P.v (z,y)
  rcases le_total (P.v (x,y)) (P.v (z,y)) with l | l
  · exact (min_le_left _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left l (P.nonneg _ _))
  · exact (min_le_right _ _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right l (P.nonneg _ _))

/-- Keep any first input. Draw only the second input from μ. -/
theorem row_common (s : C((X × X) × (Y × Y), ℝ))
    (flip : ∀ x z y w, s ((x,z),(w,y)) = -s ((x,z),(y,w))) (x : X) :
    (∫ z, common P x z ∂μ)^4 ≤ cost P μ s := by
  have cc : Continuous (common P x) := by
    apply cp
    fun_prop
  have h := gram_bound (μ:=μ) (continuous_const (y:=(1:ℝ))) cc (by simp)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h
  have le : (∫ z, common P x z * common P x z ∂μ) ≤ ∫ z, kernel P x z ∂μ := by
    have hc : Continuous (kernel P x) :=
      (kcont P).comp (continuous_const.prodMk continuous_id)
    exact integral_mono (ci (cc.mul cc)) (ci hc)
      (fun z => by simpa [sq] using common_sq P x z)
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (h.trans le) 2).trans (row_sq P μ s flip x)

def gain (f : X → ℝ) :=
  ∫ u, ((f u.1 - f u.2)^2 / 2) * common P u.1 u.2 ∂μ.prod μ

/-- Normalizing the probe and weighting by the squared difference cannot
concentrate the pair on the exceptional inputs with large common mass. -/
theorem gain_le (s : C((X × X) × (Y × Y), ℝ))
    (flip : ∀ x z y w, s ((x,z),(w,y)) = -s ((x,z),(y,w)))
    {b : ℝ} (hb : 0 ≤ b) (test : cost P μ s ≤ b^4)
    {f : X → ℝ} (cf : Continuous f) (nf : (∫ x, f x ^2 ∂μ) = 1) :
    gain P μ f ≤ 2*b := by
  have cc : Continuous (fun u : X × X => common P u.1 u.2) := by
    apply cp
    fun_prop
  let g := fun u : X × X => f u.1 ^ 2 * common P u.1 u.2
  have cg : Continuous g := ((cf.comp continuous_fst).pow 2).mul cc
  have t : (∫ u, g u ∂μ.prod μ) ≤ b := by
    rw [integral_prod g (ci cg)]
    have cb : Continuous (fun x => ∫ z, g (x,z) ∂μ) := cp cg
    have ub : (∫ x, f x ^ 2 * b ∂μ) = b := by rw [integral_mul_const, nf, one_mul]
    refine le_trans ?_ ub.le
    apply integral_mono (ci cb) (ci (by fun_prop))
    intro x
    change (∫ z, f x ^ 2 * common P x z ∂μ) ≤ f x ^ 2 * b
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_contra! h
    exact (not_lt.mpr ((row_common P μ s flip x).trans test))
      (pow_lt_pow_left₀ h hb (by decide))
  have sg : Continuous (fun u : X × X => g u.swap) := cg.comp continuous_swap
  have cl : Continuous (fun u : X × X => ((f u.1 - f u.2)^2 / 2) * common P u.1 u.2) :=
    (Continuous.div_const (((cf.comp continuous_fst).sub (cf.comp continuous_snd)).pow 2) _).mul cc
  have h : gain P μ f ≤ ∫ u, g u + g u.swap ∂μ.prod μ := by
    apply integral_mono (ci cl) (ci (cg.add sg))
    rintro ⟨x,z⟩
    have sym : common P z x = common P x z := by
      unfold common
      simp_rw [min_comm (P.v (z,_)^2)]
    have hp : 0 ≤ common P x z := integral_nonneg fun _ => le_min (sq_nonneg _) (sq_nonneg _)
    change (f x - f z)^2 / 2 * common P x z ≤
      f x^2 * common P x z + f z^2 * common P z x
    rw [sym, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (f x + f z)]) hp
  rw [integral_add (ci cg) (ci sg), integral_prod_swap] at h
  linarith

/-- A common minorizing measure would have mass at most the overlap
of every pair. Even a lower bound averaged over the second input fails. -/
theorem ceiling (s : C((X × X) × (Y × Y), ℝ))
    (flip : ∀ x z y w, s ((x,z),(w,y)) = -s ((x,z),(y,w)))
    {c : ℝ} (test : cost P μ s ≤ exp (-c)) (x : X) :
    (∫ z, common P x z ∂μ) ≤ exp (-c/4) := by
  by_contra! h
  have t := pow_lt_pow_left₀ h (exp_pos _).le (show (4:ℕ) ≠ 0 by decide)
  rw [← exp_natCast_mul, show (↑(4:ℕ):ℝ)*(-c/4) = -c by push_cast; ring] at t
  exact (not_lt.mpr ((row_common P μ s flip x).trans test)) t

end YMMassGap.SliceSwap

