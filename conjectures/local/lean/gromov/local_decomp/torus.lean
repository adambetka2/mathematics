module

public import gromov.targets
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
The smooth flat n-torus `Torus n` modeled on `R n = Fin n → ℝ` via standard
angular charts, together with its covering map `expTorus`, its standard
Clifford embedding `clifford : Torus n → R (2 * n)`, and its canonical flat
Riemannian metric `flatTorusMetric n`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Complex Filter Metric Set Topology Gromov.Targets

namespace Gromov.LocalDecomp

/-- The n-torus as a dedicated wrapper around `Fin n → Circle` so its
`ChartedSpace (R n)` structure uses standard angular coordinates without
conflicting with Mathlib's stereographic `ChartedSpace` on `Circle`. -/
@[ext]
structure Torus (n : ℕ) where
  coord : Fin n → Circle

namespace Torus

instance instTopologicalSpace (n : ℕ) : TopologicalSpace (Torus n) :=
  TopologicalSpace.induced Torus.coord inferInstance

def equivPi (n : ℕ) : Torus n ≃ₜ (Fin n → Circle) where
  toFun := Torus.coord
  invFun := Torus.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance instT2Space (n : ℕ) : T2Space (Torus n) :=
  (equivPi n).isEmbedding.t2Space

instance instCompactSpace (n : ℕ) : CompactSpace (Torus n) :=
  (equivPi n).symm.compactSpace

instance instSecondCountable (n : ℕ) : SecondCountableTopology (Torus n) :=
  (equivPi n).isInducing.secondCountableTopology

instance instNonempty (n : ℕ) : Nonempty (Torus n) :=
  ⟨⟨fun _ => 1⟩⟩

/-- Covering map `ℝⁿ → Tⁿ` given by `θ ↦ (e^{i θ₀}, …, e^{i θ_{n-1}})`. -/
def expMap (n : ℕ) (θ : R n) : Torus n :=
  ⟨fun i => Circle.exp (θ i)⟩

lemma continuous_expMap (n : ℕ) : Continuous (expMap n) :=
  (equivPi n).symm.continuous.comp (continuous_pi fun i =>
    Circle.exp.continuous.comp (continuous_apply i))

lemma circle_mem_slitPlane_iff (z : Circle) :
    (z : ℂ) ∈ slitPlane ↔ (z : ℂ) ≠ -1 := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  constructor
  · intro h hz
    apply h
    rw [hz]
    exact ⟨by norm_num, by simp⟩
  · rintro h ⟨hre, him⟩
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    apply h
    have hn : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have hre2 : (z : ℂ).re ^ 2 = 1 := by
      have hns := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Complex.normSq_apply, him, mul_zero, add_zero, hn, one_pow, ← sq] at hns
      exact hns
    have hre_neg : (z : ℂ).re = -1 := by nlinarith
    exact Complex.ext hre_neg (by simpa using him)

lemma exp_mul_I_mem_slitPlane {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    (Circle.exp t : ℂ) ∈ slitPlane := by
  rw [circle_mem_slitPlane_iff, Circle.coe_exp, Complex.exp_mul_I]
  intro h
  have him : Real.sin t = 0 := by
    have := congrArg Complex.im h
    simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using this
  have hre : Real.cos t = -1 := by
    have := congrArg Complex.re h
    simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using this
  have hsin_ne : Real.sin t ≠ 0 ∨ t = 0 := by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · left
      have := Real.sin_neg_of_neg_of_neg_pi_lt hlt ht.1
      linarith
    · right; rfl
    · left
      have := Real.sin_pos_of_pos_of_lt_pi hgt ht.2
      linarith
  rcases hsin_ne with hs | rfl
  · exact hs him
  · norm_num at hre

lemma arg_circle_exp {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    Complex.arg (Circle.exp t : ℂ) = t := by
  rw [Circle.coe_exp, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨ht.1, by linarith [ht.2]⟩

lemma arg_mem_Ioo_of_slitPlane {z : Circle} (hz : (z : ℂ) ∈ slitPlane) :
    Complex.arg (z : ℂ) ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨?_, ?_⟩
  · exact (Complex.neg_pi_lt_arg (z : ℂ))
  · refine lt_of_le_of_ne (Complex.arg_le_pi (z : ℂ)) ?_
    intro hpi
    have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul, hpi, Complex.exp_pi_mul_I] at h1
    exact (circle_mem_slitPlane_iff z).mp hz h1.symm

lemma circle_exp_arg (z : Circle) : Circle.exp (Complex.arg (z : ℂ)) = z := by
  apply Subtype.ext
  have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
  exact h1

/-- One-dimensional angular chart on `Circle` centered at `a : ℝ`. -/
def circleChart (a : ℝ) : OpenPartialHomeomorph Circle ℝ where
  toFun z := a + Complex.arg ((z * Circle.exp (-a) : Circle) : ℂ)
  invFun t := Circle.exp t
  source := {z : Circle | ((z * Circle.exp (-a) : Circle) : ℂ) ∈ slitPlane}
  target := Ioo (a - Real.pi) (a + Real.pi)
  map_source' z hz := by
    have h := arg_mem_Ioo_of_slitPlane hz
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  map_target' t ht := by
    change ((Circle.exp t * Circle.exp (-a) : Circle) : ℂ) ∈ slitPlane
    rw [← Circle.exp_add]
    exact exp_mul_I_mem_slitPlane ⟨by linarith [ht.1], by linarith [ht.2]⟩
  left_inv' z _ := by
    rw [Circle.exp_add, circle_exp_arg, mul_comm (Circle.exp a), mul_assoc, ← Circle.exp_add,
      neg_add_cancel, Circle.exp_zero, mul_one]
  right_inv' t ht := by
    rw [← Circle.exp_add, arg_circle_exp ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring
  open_source := isOpen_slitPlane.preimage
    (continuous_subtypeVal.comp (continuous_id.mul continuous_const))
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    refine continuousOn_const.add ?_
    exact Complex.continuousOn_arg.comp
      (continuous_subtypeVal.comp (continuous_id.mul continuous_const)).continuousOn
      (fun _ hz => hz)
  continuousOn_invFun := Circle.exp.continuous.continuousOn

lemma circleChart_transition_local (a b t : ℝ)
    (ht : t ∈ ((circleChart a).symm.trans (circleChart b)).source) :
    (circleChart a).symm.trans (circleChart b) =ᶠ[𝓝 t]
      fun u => u + ((circleChart b (Circle.exp t)) - t) := by
  have hball : ∃ r > 0, ball t r ⊆ ((circleChart a).symm.trans (circleChart b)).source :=
    Metric.isOpen_iff.mp ((circleChart a).symm.trans (circleChart b)).open_source t ht
  obtain ⟨r, hr, hsub⟩ := hball
  let f : ℝ → ℝ := fun u => (circleChart a).symm.trans (circleChart b) u - u
  have hf_cont : ContinuousOn f (ball t r) := by
    have h1 := ((circleChart a).symm.trans (circleChart b)).continuousOn.mono hsub
    exact h1.sub continuousOn_id
  have hval : ∀ u ∈ ball t r, Circle.exp (f u) = 1 := by
    intro u hu
    have hu' := hsub hu
    have hmem : Circle.exp u ∈ (circleChart b).source := hu'.2
    have h1 : Circle.exp (circleChart b (Circle.exp u)) = Circle.exp u :=
      (circleChart b).left_inv hmem
    change Circle.exp (circleChart b (Circle.exp u) - u) = 1
    rw [Circle.exp_sub, h1, div_self']
  have hconst : ∀ u ∈ ball t r, f u = f t := by
    have hconn : IsPreconnected (ball t r) := (convex_ball t r).isPreconnected
    have hdisc : ∀ x y : ℝ, Circle.exp x = 1 → Circle.exp y = 1 → x ≠ y →
        Real.pi ≤ |x - y| := by
      intro x y hx hy hne
      have hsub' : Circle.exp (x - y) = 1 := by rw [Circle.exp_sub, hx, hy, div_one]
      have hce : Complex.exp ((x - y : ℝ) * Complex.I) = 1 := by
        rw [← Circle.coe_exp, hsub', Circle.coe_one]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hce
      have hxy : x - y = k * (2 * Real.pi) := by
        have h2 : ((x - y : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hk
        have h3 := mul_right_cancel₀ Complex.I_ne_zero h2
        exact_mod_cast h3
      have hk0 : k ≠ 0 := by
        intro h0
        apply hne
        rw [h0, Int.cast_zero, zero_mul] at hxy
        linarith
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        exact_mod_cast this
      rw [hxy, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
    intro u hu
    by_contra hne
    have hmem_t : t ∈ ball t r := Metric.mem_ball_self hr
    have hset_open : IsOpen ((f ⁻¹' {f t}) ∩ ball t r) := by
      rw [Metric.isOpen_iff]
      intro v hv
      have hcv : ContinuousAt f v := (hf_cont v hv.2).continuousAt (Metric.isOpen_ball.mem_nhds hv.2)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp hcv Real.pi Real.pi_pos
      obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball v hv.2
      refine ⟨min δ ε, lt_min hδ hε, fun w hw => ?_⟩
      have hw_ball : w ∈ ball t r :=
        hε_ball (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _)))
      have hdist : |f w - f v| < Real.pi := by
        simpa [Real.dist_eq] using hδ_sub (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _))
      have hfw : f w = f v := by
        by_contra hne'
        exact not_le_of_gt hdist (hdisc (f w) (f v) (hval w hw_ball) (hval v hv.2) hne')
      exact ⟨hfw.trans hv.1, hw_ball⟩
    have hset_closed : IsOpen ((f ⁻¹' {f t}ᶜ) ∩ ball t r) := by
      rw [Metric.isOpen_iff]
      intro v hv
      have hcv : ContinuousAt f v := (hf_cont v hv.2).continuousAt (Metric.isOpen_ball.mem_nhds hv.2)
      have hne' : f v ≠ f t := hv.1
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp hcv (|f v - f t|)
        (abs_pos.mpr (sub_ne_zero.mpr hne'))
      obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball v hv.2
      refine ⟨min δ ε, lt_min hδ hε, fun w hw => ?_⟩
      have hw_ball : w ∈ ball t r :=
        hε_ball (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _)))
      have hdist : |f w - f v| < |f v - f t| := by
        simpa [Real.dist_eq] using hδ_sub (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _))
      refine ⟨fun heq => ?_, hw_ball⟩
      rw [heq, abs_sub_comm] at hdist
      exact lt_irrefl _ hdist
    have hcov : ball t r ⊆ ((f ⁻¹' {f t}) ∩ ball t r) ∪ ((f ⁻¹' {f t}ᶜ) ∩ ball t r) := by
      intro v hv
      by_cases h : f v = f t
      · exact Or.inl ⟨h, hv⟩
      · exact Or.inr ⟨h, hv⟩
    obtain ⟨w, _, hw1, hw2⟩ := hconn _ _ hset_open hset_closed hcov
      ⟨t, hmem_t, rfl, hmem_t⟩ ⟨u, hu, hne, hu⟩
    exact hw2.1 hw1.1
  filter_upwards [Metric.ball_mem_nhds t hr] with u hu
  have hc : ((circleChart a).symm.trans (circleChart b)) u - u =
      circleChart b (Circle.exp t) - t := hconst u hu
  change ((circleChart a).symm.trans (circleChart b)) u = u + (circleChart b (Circle.exp t) - t)
  linarith

/-- Product angular chart on `Torus n` centered at `a : R n`. -/
def angularChart {n : ℕ} (a : R n) : OpenPartialHomeomorph (Torus n) (R n) where
  toFun p i := circleChart (a i) (p.coord i)
  invFun x := expMap n x
  source := {p : Torus n | ∀ i, p.coord i ∈ (circleChart (a i)).source}
  target := {x : R n | ∀ i, x i ∈ (circleChart (a i)).target}
  map_source' p hp i := (circleChart (a i)).map_source (hp i)
  map_target' x hx i := (circleChart (a i)).map_target (hx i)
  left_inv' p hp := Torus.ext (funext fun i => (circleChart (a i)).left_inv (hp i))
  right_inv' x hx := by
    funext i
    exact (circleChart (a i)).right_inv (hx i)
  open_source := by
    have : {p : Torus n | ∀ i, p.coord i ∈ (circleChart (a i)).source} =
        ⋂ i : Fin n, (fun p : Torus n => p.coord i) ⁻¹' (circleChart (a i)).source := by
      ext p; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (circleChart (a i)).open_source.preimage ((continuous_apply i).comp (equivPi n).continuous)
  open_target := by
    have : {x : R n | ∀ i, x i ∈ (circleChart (a i)).target} =
        ⋂ i : Fin n, (fun x : R n => x i) ⁻¹' (circleChart (a i)).target := by
      ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (circleChart (a i)).open_target.preimage (continuous_apply i)
  continuousOn_toFun := by
    refine continuousOn_pi.mpr fun i => ?_
    exact (circleChart (a i)).continuousOn.comp
      ((continuous_apply i).comp (equivPi n).continuous).continuousOn
      (fun p hp => hp i)
  continuousOn_invFun := (continuous_expMap n).continuousOn

/-- Choose an angular chart center for any point `p : Torus n`. -/
def centerOf {n : ℕ} (p : Torus n) : R n :=
  fun i => Complex.arg (p.coord i : ℂ)

lemma mem_angularChart_centerOf {n : ℕ} (p : Torus n) :
    p ∈ (angularChart (centerOf p)).source := by
  intro i
  change ((p.coord i * Circle.exp (-Complex.arg (p.coord i : ℂ)) : Circle) : ℂ) ∈ slitPlane
  rw [Circle.exp_neg, circle_exp_arg, mul_inv_cancel, Circle.coe_one]
  exact Complex.one_mem_slitPlane

instance instChartedSpace (n : ℕ) : ChartedSpace (R n) (Torus n) where
  atlas := Set.range (angularChart (n := n))
  chartAt p := angularChart (centerOf p)
  mem_chart_source p := mem_angularChart_centerOf p
  chart_mem_atlas p := ⟨centerOf p, rfl⟩

lemma angularChart_transition_local {n : ℕ} (a b x : R n)
    (hx : x ∈ ((angularChart a).symm.trans (angularChart b)).source) :
    (angularChart a).symm.trans (angularChart b) =ᶠ[𝓝 x]
      fun y => y + (angularChart b (expMap n x) - x) := by
  have hi : ∀ i : Fin n, ∀ᶠ u in 𝓝 (x i),
      ((circleChart (a i)).symm.trans (circleChart (b i))) u =
        u + (circleChart (b i) (Circle.exp (x i)) - x i) := by
    intro i
    exact circleChart_transition_local (a i) (b i) (x i) ⟨hx.1 i, hx.2 i⟩
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      ((circleChart (a i)).symm.trans (circleChart (b i))) (y i) =
        y i + (circleChart (b i) (Circle.exp (x i)) - x i) := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.tendsto (hi i))
  filter_upwards [hall] with y hy
  funext i
  exact hy i

instance instIsManifold (n : ℕ) : IsManifold 𝓘(ℝ, R n) ∞ (Torus n) where
  compatible := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine mem_groupoid_of_pregroupoid.mpr ⟨?_, ?_⟩
    · intro x hx
      have hx' : x ∈ ((angularChart a).symm.trans (angularChart b)).source := hx.1
      have he : (angularChart a).symm.trans (angularChart b) =ᶠ[𝓝 x]
          fun y => y + (angularChart b (expMap n x) - x) :=
        angularChart_transition_local a b x hx'
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq he).contDiffWithinAt
    · intro x hx
      have hx' : x ∈ ((angularChart b).symm.trans (angularChart a)).source := by
        simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target] using hx.1
      have he : (angularChart b).symm.trans (angularChart a) =ᶠ[𝓝 x]
          fun y => y + (angularChart a (expMap n x) - x) :=
        angularChart_transition_local b a x hx'
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq he).contDiffWithinAt

/-- An angular chart bundled as a `Chart n (Torus n)`. -/
def stdChart {n : ℕ} (a : R n) : Chart n (Torus n) :=
  ⟨angularChart a, ⟨a, rfl⟩⟩

/-- Standard Clifford isometric embedding `Tⁿ → ℝ^{2n}`, sending
`(z₀, …, z_{n-1})` to `(Re z₀, Im z₀, …, Re z_{n-1}, Im z_{n-1})`. -/
def clifford (n : ℕ) (p : Torus n) : R (2 * n) :=
  fun r =>
    let i : Fin n := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if r.val % 2 = 0 then (p.coord i : ℂ).re else (p.coord i : ℂ).im

/-- Standard Clifford embedding into `ℝ^q` (padded by zeros when `2 * n ≤ q`). -/
def cliffordPad (n q : ℕ) (p : Torus n) : R q :=
  fun r =>
    if h : r.val < 2 * n then clifford n p ⟨r.val, h⟩ else 0

/-- The canonical flat Riemannian metric on `Torus n`, defined as the metric
induced by the standard Clifford embedding `Tⁿ → ℝ^{2n}`. In every angular
chart its coordinate matrix is identically `δ_{ij}`. -/
def flatTorusMetric (n : ℕ) : Tensors n (Torus n) :=
  metric (clifford n)

/-- Periodicity of a function on `ℝⁿ` with period `2π` in every coordinate. -/
def Periodic {n : ℕ} {F : Type*} (f : R n → F) : Prop :=
  ∀ (x : R n) (i : Fin n), f (x + (2 * Real.pi) • basisVector i) = f x

/-- Standard Euclidean inner product matrix `δ_{ij}` on `ℝⁿ`. -/
def flatMetric (n : ℕ) : Mat n :=
  fun i j => if i = j then 1 else 0

end Torus
end Gromov.LocalDecomp
end
