import YangMills.Wightman
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# One discrete spatial translation detects every positive energy

Use two small opposite boosts. A vector fixed by one spatial step is
fixed by all its integer multiples. The two boosted copies of a large
multiple differ by any prescribed time translation, exactly.
This argument uses the external coordinates, with time in slot 3.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace YMMassGap.Shift.OpenAI

def c (b : ℝ) := Real.sqrt (1 + b^2)

theorem c_sq (b : ℝ) : c b ^ 2 = 1 + b^2 := Real.sq_sqrt (by positivity)

def boostVec (b : ℝ) (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 ![c b*x 0 + b*x 3, x 1, x 2, b*x 0 + c b*x 3]

theorem cancel (b : ℝ) (x : Spacetime) : boostVec (-b) (boostVec b x) = x := by
  have hn : c (-b) = c b := by simp [c]
  ext i
  fin_cases i <;> simp [boostVec, hn]
  · linear_combination x 0 * c_sq b
  · linear_combination x 3 * c_sq b

def boostMap (b : ℝ) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap {
    toFun := boostVec b
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [boostVec] <;> ring
    map_smul' := by
      intro a x
      ext i
      fin_cases i <;> simp [boostVec] <;> ring }

theorem det (b : ℝ) : LinearMap.det (boostMap b).toLinearMap = 1 := by
  let e := PiLp.basisFun 2 ℝ Axis
  have entry (i j : Axis) :
      LinearMap.toMatrix e e (boostMap b).toLinearMap i j =
        boostVec b (EuclideanSpace.single j 1) i := by
    rw [LinearMap.toMatrix_apply]
    simp [e, boostMap, EuclideanSpace.single]
  rw [← LinearMap.det_toMatrix e, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, entry, Fin.succAbove,
    boostVec, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  linear_combination c_sq b

theorem spatial_sq (x : Spacetime) :
    ‖spatial x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [spatial, Real.norm_eq_abs, sq_abs]

theorem preserves (b : ℝ) (x : Spacetime) :
    minkowskiSquare (boostVec b x) = minkowskiSquare x := by
  simp [minkowskiSquare, spatial_sq, time, timeAxis, boostVec]
  linear_combination ((x 3)^2 - (x 0)^2) * c_sq b

theorem forward (b : ℝ) (x : Spacetime) (hx : x ∈ forwardCone) :
    boostVec b x ∈ forwardCone := by
  change ‖spatial x‖ ≤ time x at hx
  have h0 := (norm_nonneg _).trans hx
  have hl := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h1 : |x 0| ≤ time x := by
    apply (sq_le_sq₀ (abs_nonneg _) h0).mp
    rw [sq_abs]
    rw [spatial_sq] at hl
    linarith only [hl, sq_nonneg (x 1), sq_nonneg (x 2)]
  have hc : |b| ≤ c b := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
  have ht : 0 ≤ time (boostVec b x) := by
    have h := mul_le_mul hc h1 (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_mul] at h
    change 0 ≤ b*x 0 + c b * time x
    linarith only [h, neg_le_abs (b*x 0)]
  apply (sq_le_sq₀ (norm_nonneg _) ht).mp
  have hm := preserves b x
  unfold minkowskiSquare at hm
  linarith only [hl, hm]

def boost (b : ℝ) : ProperLorentz :=
  ⟨⟨boostMap b, boostMap (-b),
    ContinuousLinearMap.ext fun x => by
      change boostVec b (boostVec (-b) x) = x
      simpa only [neg_neg] using cancel (-b) x,
    ContinuousLinearMap.ext (cancel b)⟩,
    det b, preserves b, fun x => ⟨fun h => by
      have := forward (-b) (boostVec b x) h
      rwa [cancel] at this, forward b x⟩⟩

theorem boost_zero : (boost 0).val = 1 := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  change boostVec 0 x = x
  ext i
  fin_cases i <;> simp [boostVec, c]

theorem continuous_boost : Continuous boost := by
  have h : Continuous boostMap := by
    apply continuous_clm_apply.mpr
    intro x
    change Continuous (fun b => boostVec b x)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [c] <;> fun_prop
  apply continuous_induced_rng.mpr
  exact Units.continuous_iff.mpr ⟨h,h.comp continuous_neg⟩

def space (z : ℝ) : Spacetime := EuclideanSpace.single 0 z

def clock (t : ℝ) : Spacetime := EuclideanSpace.single timeAxis t

theorem split (t z : ℝ) (hz : z ≠ 0) :
    boostVec (t/(2*z)) (space z) = clock t + boostVec (-(t/(2*z))) (space z) := by
  have hc : c (-(t/(2*z))) = c (t/(2*z)) := by simp [c]
  ext i
  fin_cases i <;> norm_num [boostVec, space, clock, timeAxis, hc, EuclideanSpace.single, PiLp.single_apply]
  field_simp
  ring


variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

def transform (b : ℝ) : T.poincare.Symmetry :=
  T.poincare.coordinates.symm (boost b, 0)

def V (b : ℝ) := T.poincare.onStates (transform T b)

theorem semidirect (b : ℝ) (x : Spacetime) (u : H.carrier) :
    T.translations.operator (boostVec b x) (V T b u) =
      V T b (T.translations.operator x u) := by
  let P := T.poincare
  have eq : P.coordinates (transform T b) = (boost b, 0) := P.coordinates.apply_symm_apply _
  have gr : P.pureTranslation (boostVec b x) * transform T b =
      transform T b * P.pureTranslation x := by
    apply P.coordinates.injective
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [(P.productCoordinates ..).1, (P.productCoordinates ..).1,
        (P.translationCoordinates _).1, (P.translationCoordinates _).1, one_mul, mul_one]
    rw [(P.productCoordinates ..).2, (P.productCoordinates ..).2,
      (P.translationCoordinates _).2, (P.translationCoordinates _).2, eq]
    simp only [map_zero, zero_add, add_zero]
    rfl
  rw [← T.translationCompatibility, ← T.translationCompatibility]
  change ((P.onStates _).comp (P.onStates (transform T b))) u =
    ((P.onStates (transform T b)).comp (P.onStates _)) u
  rw [← P.composition, ← P.composition, gr]

theorem V_zero (u : H.carrier) : V T 0 u = u := by
  have h : transform T 0 = 1 := by
    apply T.poincare.coordinates.injective
    rw [transform, Homeomorph.apply_symm_apply]
    exact Prod.ext (Subtype.ext (boost_zero.trans T.poincare.identityCoordinates.1.symm))
      T.poincare.identityCoordinates.2.symm
  rw [V,h,T.poincare.identity]
  rfl

theorem V_cont (u : H.carrier) : Continuous (fun b => V T b u) :=
  (T.poincare.stronglyContinuous u).comp
    (T.poincare.coordinates.symm.continuous.comp (continuous_boost.prodMk continuous_const))

theorem U_add (x y : Spacetime) (u : H.carrier) :
    T.translations.operator (x+y) u =
      T.translations.operator x (T.translations.operator y u) :=
  DFunLike.congr_fun (T.translations.add x y).symm u

theorem U_dist (x : Spacetime) (u v : H.carrier) :
    dist (T.translations.operator x u) (T.translations.operator x v) = dist u v := by
  rw [dist_eq_norm, ← map_sub, T.translations.unitary, dist_eq_norm]

theorem cost_boost {z : ℝ} {u : H.carrier} (h : T.translations.operator (space z) u = u)
    (b : ℝ) : dist (T.translations.operator (boostVec b (space z)) u) u ≤
      2 * dist (V T b u) u := by
  let W := T.translations.operator (boostVec b (space z))
  have hi : W (V T b u) = V T b u := by rw [show W = _ from rfl, semidirect, h]
  calc
    _ ≤ dist (W u) (W (V T b u)) + dist (W (V T b u)) u := dist_triangle ..
    _ = _ := by
      rw [U_dist, hi, dist_comm u, two_mul]

/-- No spatial momentum atom or absolute continuity theorem is assumed. -/
theorem time_fixed {z : ℝ} (hz : 0 < z) {u : H.carrier}
    (h : T.translations.operator (space z) u = u) (t : ℝ) :
    T.translations.operator (clock t) u = u := by
  have mul (n : ℕ) : T.translations.operator (space (n*z)) u = u := by
    induction n with
    | zero =>
      have zero : space 0 = 0 := by ext i; simp [space, EuclideanSpace.single, PiLp.single_apply]
      rw [Nat.cast_zero, zero_mul, zero, T.translations.identity]
      rfl
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, show space ((n:ℝ)*z + z) =
        space (n*z) + space z from PiLp.single_add 2 0, U_add, h, ih]
  let b (n : ℕ) := t/(2*(n*z))
  have hl : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hz).const_mul_atTop (by norm_num))
  have cv {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => 2 * dist (V T (f n) u) u) atTop (𝓝 0) := by
    have hc := (((V_cont T u).tendsto 0).comp hf).dist (tendsto_const_nhds (x:=u))
    simpa [Function.comp_def, V_zero] using hc.const_mul 2
  have hnl : Tendsto (fun n => -b n) atTop (𝓝 0) := by simpa using hl.neg
  have he := (cv hnl).add (cv hl)
  rw [zero_add] at he
  apply dist_le_zero.mp
  apply ge_of_tendsto he
  filter_upwards [eventually_gt_atTop 0] with n hn
  let x := boostVec (-(b n)) (space (n*z))
  have hx : boostVec (b n) (space (n*z)) = clock t + x :=
    split t _ (by positivity)
  have hc := cost_boost T (mul n) (b n)
  rw [hx, U_add] at hc
  refine (dist_triangle _ (T.translations.operator (clock t)
    (T.translations.operator x u)) _).trans (add_le_add ?_ hc)
  rw [U_dist, dist_comm]
  exact cost_boost T (mul n) (-(b n))


/-- Uniqueness of characteristic functions identifies the *entire*
time marginal with its pushforward under the zero map. -/
theorem law_zero (h0 : T.W0) {u : H.carrier}
    (h : ∀ t, T.translations.operator (clock t) u = u) :
    (T.energyMomentum.diagonal u).map time =
      (T.energyMomentum.diagonal u).map (fun _ => (0:ℝ)) := by
  have ct : Continuous time := PiLp.continuous_apply 2 _ _
  have cm (t : ℝ) : Continuous (fun r : ℝ => Complex.exp (t*r*Complex.I)) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_apply_real,
    integral_map ct.aemeasurable (cm t).aestronglyMeasurable,
    integral_map measurable_const.aemeasurable (cm t).aestronglyMeasurable]
  have h1 := h0.spectralRepresentation u (clock t)
  have h2 := h0.spectralRepresentation u 0
  rw [h t, charFun_apply] at h1
  rw [T.translations.identity, ContinuousLinearMap.id_apply, charFun_apply] at h2
  simpa only [clock, time, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    starRingEnd_apply, star_trivial, inner_zero_right, Complex.ofReal_mul,
    Complex.ofReal_zero, mul_zero] using h1.trans h2.symm

def diff (z : ℝ) : H.Operator :=
  T.translations.operator (space z) - ContinuousLinearMap.id ℂ _

/-- A projection vanishing on (U(z)-1) of a total family has range
fixed by U(z). No commutation of operators has to be postulated. -/
theorem fixed_range {P : H.Operator} (hP : P.adjoint = P)
    {A : Set H.carrier} (ha : Dense (Submodule.span ℂ A : Set H.carrier))
    {z : ℝ} (hd : ∀ u ∈ A, P (diff T z u) = 0) (v : H.carrier) :
    T.translations.operator (space z) (P v) = P v := by
  let R := P.comp (diff T z)
  have hk : Submodule.span ℂ A ≤ LinearMap.ker R.toLinearMap :=
    Submodule.span_le.mpr fun u hu => hd u hu
  have hv : P (diff T z (P v)) = 0 :=
    closure_minimal (s := (Submodule.span ℂ A : Set H.carrier)) (fun _ hx => hk hx)
      R.isClosed_ker (ha (P v))
  have hi : inner ℂ (P v) (diff T z (P v)) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP, hv, inner_zero_right]
  change inner ℂ (P v) (T.translations.operator (space z) (P v) - P v) = 0 at hi
  rw [inner_sub_right, sub_eq_zero] at hi
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_rev, @norm_sub_sq ℂ, hi, T.translations.unitary, inner_self_eq_norm_sq]
  ring

/-- Test one spatial step on a total set of positive-time vectors. -/
theorem projection_zero (h0 : T.W0) {z δ : ℝ} (hz : 0 < z)
    {A : Set H.carrier} (ha : Dense (Submodule.span ℂ A : Set H.carrier))
    (h : ∀ u ∈ A, (T.energyMomentum.diagonal (diff T z u)).map time (Ioo 0 δ) = 0) :
    T.energyMomentum.projection (time ⁻¹' Ioo 0 δ) = 0 := by
  let P := T.energyMomentum.projection (time ⁻¹' Ioo 0 δ)
  have ct : Continuous time := PiLp.continuous_apply 2 _ _
  have hm := measurableSet_Ioo (a:=(0:ℝ)) (b:=δ) |>.preimage ct.measurable
  have hid : P.comp P = P := by
    unfold P
    rw [T.energyMomentum.intersection hm hm, inter_self]
  have hP : P.adjoint = P := T.energyMomentum.selfAdjoint hm
  have kill (u : H.carrier) (hu : (T.energyMomentum.diagonal u).map time (Ioo 0 δ) = 0) :
      P u = 0 := by
    rw [Measure.map_apply ct.measurable measurableSet_Ioo] at hu
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← ContinuousLinearMap.adjoint_inner_right, hP, ← ContinuousLinearMap.comp_apply, hid]
    unfold P
    rw [← T.energyMomentum.diagonalIdentity hm, Measure.real_def, hu]
    simp
  apply ContinuousLinearMap.ext
  intro v
  have ht := time_fixed T hz (fixed_range T hP ha (fun u hu => kill _ (h u hu)) v)
  have law := law_zero T h0 ht
  have hzv : (T.energyMomentum.diagonal (P v)).map time (Ioo 0 δ) = 0 := by
    rw [law, Measure.map_apply measurable_const measurableSet_Ioo]
    simp
  have hv := kill _ hzv
  rw [← ContinuousLinearMap.comp_apply, hid] at hv
  exact hv

end YMMassGap.Shift.OpenAI
