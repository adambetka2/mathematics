module

public import ym_mass_gap.shift.jensen
public import ym_mass_gap.shift.analytic_integral

/-!
# A bounded holomorphic disk with spacelike boundary

At the center the integral is the ordinary energy Laplace transform.
On the circle the axial velocity is Re z. Multiplication by 1-z²
suppresses the two exceptional points without changing the center.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Metric Complex Filter Set
open scoped Topology

namespace YMMassGap.Shift.Charge

def mob (z : ℂ) := (1+z)/(1-z)

theorem mob_re (z : ℂ) : (mob z).re = (1-‖z‖^2)/normSq (1-z) := by
  simp only [mob,div_re,← normSq_eq_norm_sq z, normSq_apply z,add_re,add_im,sub_re,sub_im,
    one_re,one_im]
  ring

theorem mob_pos {z : ℂ} (h : ‖z‖ ≤ 1) : 0 ≤ (mob z).re := by
  rw [mob_re]
  exact div_nonneg (by nlinarith [norm_nonneg z]) (normSq_nonneg _)

theorem circle_sq {z : ℂ} (h : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  simpa only [normSq_apply,← sq,h,one_pow] using normSq_eq_norm_sq z

theorem mob_circle {z : ℂ} (h : ‖z‖ = 1) (hi : z.im ≠ 0) :
    mob z = ((1+z.re)/z.im : ℝ) * I := by
  have hn : normSq (1-z) ≠ 0 := by
    apply (normSq_pos.mpr _).ne'
    intro e
    rw [← sub_eq_zero.mp e] at hi
    exact hi one_im
  apply Complex.ext
  · simp [mob_re,h]
  rw [mob,div_im,mul_im,ofReal_im,ofReal_re,I_re,I_im]
  simp only [add_im,add_re,sub_re,sub_im,one_im,one_re]
  field_simp
  simp only [normSq_apply,sub_re,sub_im,one_re,one_im]
  linear_combination (1-z.re)*circle_sq h

theorem pole {z : ℂ} (h : ‖z‖ = 1) (hi : z.im = 0) : 1-z^2 = 0 := by
  apply sub_eq_zero.mpr
  apply Complex.ext <;> simp [pow_two,hi]
  nlinarith [circle_sq h]

def ray (n : ℕ) (z : ℂ) (E k : ℝ) :=
  Complex.exp (-n*(mob z * ↑(max (E+k) 0) + mob (-z) * ↑(max (E-k) 0)))

def leaf (n : ℕ) (z : ℂ) (E k : ℝ) := (1-z^2)*ray n z E k

theorem ray_bound (n : ℕ) {z : ℂ} (h : ‖z‖ ≤ 1) (E k : ℝ) : ‖ray n z E k‖ ≤ 1 := by
  rw [ray,Complex.norm_exp,Real.exp_le_one_iff,neg_mul,neg_re,neg_nonpos]
  simp only [Complex.mul_re,Complex.add_re,natCast_re,natCast_im,ofReal_im,
    ofReal_re,mul_zero,zero_mul,sub_zero]
  have h' := mob_pos (z:=-z) (by rwa [norm_neg])
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (mul_nonneg (mob_pos h) (le_max_right _ _)) (mul_nonneg h' (le_max_right _ _)))

theorem leaf_bound (n : ℕ) {z : ℂ} (h : ‖z‖ ≤ 1) (E k : ℝ) : ‖leaf n z E k‖ ≤ 2 := by
  rw [leaf,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (ray_bound n h E k)).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_pow]
  nlinarith [norm_nonneg z]

theorem leaf_diff_at (n : ℕ) (E k : ℝ) {z : ℂ} (u : 1-z ≠ 0) (v : 1- -z ≠ 0) :
    DifferentiableAt ℂ (fun w => leaf n w E k) z := by
  unfold leaf ray mob
  fun_prop (disch:=assumption)

theorem leaf_diff (n : ℕ) (E k : ℝ) :
    DifferentiableOn ℂ (fun z => leaf n z E k) (ball 0 1) := by
  have a {w : ℂ} (h : ‖w‖ < 1) : 1-w ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at h
    exact lt_irrefl _ h
  intro z hz
  rw [mem_ball_zero_iff] at hz
  exact (leaf_diff_at n E k (a hz) (a (by rwa [norm_neg]))).differentiableWithinAt

theorem leaf_cont (n : ℕ) (E k : ℝ) :
    ContinuousOn (fun z => leaf n z E k) (closedBall 0 1) := by
  intro z _
  by_cases e : 1-z^2 = 0
  · have s : Tendsto (fun w : ℂ => 1-w^2) (𝓝[closedBall 0 1] z) (𝓝 0) := by
      simpa only [e] using (show Continuous (fun w : ℂ => 1-w^2) by fun_prop).continuousWithinAt
        (x:=z) (s:=closedBall 0 1) |>.tendsto
    have q : leaf n z E k = 0 := by simp [leaf,e]
    rw [ContinuousWithinAt,q]
    refine s.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a:=1) ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ray_bound n (mem_closedBall_zero_iff.mp hw) E k
  refine (leaf_diff_at n E k ?_ ?_).continuousAt.continuousWithinAt
  · intro h
    simp [← sub_eq_zero.mp h] at e
  · intro h
    have hz : z = -1 := neg_injective ((sub_eq_zero.mp h).symm.trans (by simp))
    simp [hz] at e

theorem leaf_start (n : ℕ) {E k : ℝ} (h : |k| ≤ E) :
    leaf n 0 E k = ↑(Real.exp (-(2*n*E))) := by
  have a := abs_le.mp h
  simp only [leaf,ray,mob,max_eq_left (show 0 ≤ E+k by linarith),
    max_eq_left (show 0 ≤ E-k by linarith),zero_pow (two_ne_zero),neg_zero,sub_zero,add_zero,
    div_one,one_mul,ofReal_exp,ofReal_neg,ofReal_mul,ofReal_ofNat,ofReal_natCast,ofReal_add,ofReal_sub]
  congr 1
  ring

theorem leaf_circle (n : ℕ) {E k : ℝ} (h : |k| ≤ E)
    {z : ℂ} (hz : ‖z‖ = 1) (hi : z.im ≠ 0) :
    leaf n z E k = (1-z^2)*Complex.exp (((-2*n/z.im)*(z.re*E+k) : ℝ)*I) := by
  have a := abs_le.mp h
  unfold leaf ray
  rw [max_eq_left (show 0 ≤ E+k by linarith),max_eq_left (show 0 ≤ E-k by linarith),
    mob_circle hz hi,mob_circle (z:=-z) (by rwa [norm_neg]) (by simpa)]
  simp only [neg_re,neg_im]
  push_cast
  congr 2
  ring

structure Good (F : ℕ → ℂ → ℂ) : Prop where
  diff : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1)
  cont : ∀ n, ContinuousOn (F n) (closedBall 0 1)
  bound : ∃ K : ℝ, ∀ n, ∀ z : ℂ, ‖z‖ = 1 → ‖F n z‖ ≤ K

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {E k : X → ℝ}

def disk (μ : Measure X) (E k : X → ℝ) (n : ℕ) (z : ℂ) :=
  ∫ u, leaf n z (E u) (k u) ∂μ

theorem disk_good (μ : Measure X) [IsFiniteMeasure μ]
    (he : Continuous E) (hk : Continuous k) : Good (disk μ E k) := by
  let f (n : ℕ) (z : ℂ) (u : X) := leaf n z (E u) (k u)
  have m (n z) : AEStronglyMeasurable (f n z) μ :=
    (show Continuous (f n z) by unfold f leaf ray; fun_prop).aestronglyMeasurable
  have i : Integrable (fun _ : X => (2:ℝ)) μ := integrable_const _
  refine ⟨?_,?_,∫ _ : X, (2:ℝ) ∂μ,?_⟩
  · intro n z hz
    obtain ⟨r,hr,inb⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
    have sub : ball z (2*(r/2)) ⊆ ball 0 1 := by rwa [show 2*(r/2) = r by ring]
    exact (Wave.differentiable_integral (F:=f n) (by positivity : 0 < r/2)
      (fun x => (leaf_diff n _ _).mono sub) (fun w _ => m _ w)
      (fun x _ hw => leaf_bound n (mem_ball_zero_iff.mp (sub hw)).le _ _) i).differentiableWithinAt
  · intro n
    exact continuousOn_of_dominated (F:=f n) (fun z _ => m n z)
      (fun z hz => .of_forall fun _ => leaf_bound n (mem_closedBall_zero_iff.mp hz) _ _)
      i (.of_forall fun x => leaf_cont n (E x) (k x))
  · intro n z hz
    exact norm_integral_le_of_norm_le i (.of_forall fun _ => leaf_bound n hz.le _ _)

omit [BorelSpace X] [TopologicalSpace X] [IsFiniteMeasure μ] in
theorem disk_circle (h : ∀ᵐ u ∂μ, |k u| ≤ E u) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    (hi : z.im ≠ 0) : disk μ E k n z = (1-z^2) *
      ∫ u, Complex.exp (((-2*n/z.im)*(z.re*E u+k u) : ℝ)*I) ∂μ := by
  rw [disk,← integral_const_mul]
  exact integral_congr_ae (h.mono fun _ hh => leaf_circle n hh hz hi)

omit [BorelSpace X] [TopologicalSpace X] [IsFiniteMeasure μ] in
theorem disk_pole (μ : Measure X) (E k : X → ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    (hi : z.im = 0) : disk μ E k n z = 0 := by
  simp [disk,leaf,pole hz hi]

omit [IsFiniteMeasure μ] in
theorem disk_center (he : Continuous E) (h : ∀ᵐ u ∂μ, |k u| ≤ E u) (n : ℕ) :
    disk μ E k n 0 = ↑(laplace (μ.map fun u => 2 * E u) n) := by
  rw [disk,laplace,integral_map (show Continuous (fun u => 2 * E u) by fun_prop).aemeasurable
    (by fun_prop),← integral_complex_ofReal]
  refine integral_congr_ae (h.mono fun u hu => ?_)
  dsimp only
  rw [leaf_start n hu]
  congr 2
  ring

end

def mixAxis (F G J : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (1+z^2)^2*F n z + (2*z)^2*G n z + (1+z^2)*(2*z)*(J n z - F n z - G n z)

theorem mix_center (F G J : ℕ → ℂ → ℂ) (n : ℕ) :
    mixAxis F G J n 0 = F n 0 := by simp [mixAxis]

theorem Good.mix {F G J : ℕ → ℂ → ℂ} (f : Good F) (g : Good G) (j : Good J) :
    Good (mixAxis F G J) := by
  obtain ⟨a,ha⟩ := f.bound
  obtain ⟨b,hb⟩ := g.bound
  obtain ⟨d,hd⟩ := j.bound
  refine ⟨fun n => ?_,fun n => ?_,2^2*a + 2^2*b + 2*2*(d+a+b),fun n z hz => ?_⟩
  · have := f.diff n
    have := g.diff n
    have := j.diff n
    unfold mixAxis
    fun_prop
  · have := f.cont n
    have := g.cont n
    have := j.cont n
    unfold mixAxis
    fun_prop
  · have e : ‖1+z^2‖ ≤ 2 := (norm_add_le _ _).trans (by norm_num [norm_pow,hz])
    have u : ‖2*z‖ = 2 := by norm_num [norm_mul,hz]
    unfold mixAxis
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul,norm_mul,norm_pow,norm_pow,u]
      gcongr
      · exact ha n z hz
      · exact hb n z hz
    · rw [norm_mul,norm_mul,u]
      refine mul_le_mul (by gcongr) ?_ (norm_nonneg _) (by norm_num)
      exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hd _ _ hz) (ha _ _ hz))) (hb _ _ hz))

theorem circle_poly {z : ℂ} (h : ‖z‖ = 1) : 1+z^2 = (2*z)*↑z.re := by
  apply Complex.ext <;> simp [pow_two] <;> nlinarith [circle_sq h]

theorem mix_circle (F G J : ℕ → ℂ → ℂ) (n : ℕ) {z : ℂ} (h : ‖z‖ = 1) :
    mixAxis F G J n z = (2*z)^2 *
      (↑z.re^2*F n z + G n z + ↑z.re*(J n z - F n z - G n z)) := by
  rw [mixAxis,circle_poly h]
  ring

/-- Each individual direction gives the same rate. There is no
uniformity requirement in direction, even on compact arcs. -/
theorem Good.exclusion {F : ℕ → ℂ → ℂ} (good : Good F) {M : ℝ} (hm : 0 < M)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (pos : ∀ᵐ u ∂ρ, 0 ≤ u)
    (center : ∀ n, F n 0 = ↑(laplace ρ n))
    (small : ∀ α : ℝ, 0 ≤ α → α < M →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ n : ℕ in atTop, Real.exp (α*n)*‖F n z‖ ≤ 1) :
    ρ (Iio M) = 0 := by
  obtain ⟨K,b⟩ := good.bound
  have exc {d : ℝ} (hd : d < M) : ρ (Iio d) = 0 := by
    obtain ⟨α,ha,ha'⟩ := exists_between (max_lt hm hd)
    have h := pointwise_rate (le_of_max_le_left ha.le) (lt_of_le_of_lt (le_max_right _ _) ha)
      good.diff good.cont b (small _ (le_of_max_le_left ha.le) ha')
    have t : ∀ᶠ n : ℕ in atTop, tilt ρ d n ≤ 1 := by
      filter_upwards [h] with n hn
      rw [center,Complex.norm_real,Real.norm_eq_abs] at hn
      have u := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (Real.exp_pos (d*n)).le
      simpa only [tilt,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] using u
    obtain ⟨N,hN⟩ := eventually_atTop.1 t
    obtain ⟨A,hA⟩ := ((Set.finite_Iio N).image (tilt ρ d)).bddAbove
    apply no_low pos (M:=max A 1)
    intro n
    rcases lt_or_ge n N with hn | hn
    · exact le_max_of_le_left (hA (mem_image_of_mem _ hn))
    · exact le_max_of_le_right (hN n hn)
  have sub : Iio M ⊆ ⋃ j : ℕ, Iio (M - (j+1 : ℝ)⁻¹) := by
    intro x hx
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_Iio.mp hx))
    rw [one_div] at hj
    exact mem_iUnion.mpr ⟨j,mem_Iio.mpr (by linarith)⟩
  exact measure_mono_null sub (measure_iUnion_null fun _ => exc (sub_lt_self _ (by positivity)))

end YMMassGap.Shift.Charge
