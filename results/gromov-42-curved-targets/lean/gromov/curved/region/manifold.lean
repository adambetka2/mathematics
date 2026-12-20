module

public import gromov.curved.region.program
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Unconditional open-dense regional Item 42 (`Generic ∧ Inverts`) for EVERY smooth
pseudo-Riemannian manifold `(N^q, h)` of arbitrary signature and EVERY smooth source
manifold `M^n` in EVERY dimension pair `0 < n, slots n < q` — with NO `FiniteAlgebra`,
analyticity, or low-dimension assumption. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Region

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
open Background
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q : ℕ}

/-- A single regional program `Works n hm V` supplies a uniform-order `Atlas.ChartSolver`
for EVERY closed subset `L ⊆ V` with the SAME jet order `A.bound`. -/
def planChartSolver {m : R q → Mat q} (hm : Metric m) {V L : Set (R q)}
    (hV : IsOpen V) (hLc : IsClosed L) (hLV : L ⊆ V)
    (A : Plan n q) (hAw : A.WorksOn hm V)
    (hAd : ∀ K ⊆ V, Atlas.DenseOnPatches (A.validOver m K)) :
    Atlas.ChartSolver n A.bound m L where
  test := A.valid m ∩ value n A.bound (R q) ⁻¹' V
  op := A.formula m
  opened := (A.opened hm).inter (hV.preimage (value n A.bound (R q)).continuous)
  dense := ⟨A.validOver m L, Region.opened hm A hLc, hAd L hLV, fun _ hz hL => ⟨hz hL, hLV hL⟩⟩
  smooth := fun z hz => A.smooth_formula hm z hz.1
  solves := fun ho hx hmeet hg hsym x hxU =>
    A.correct hm hAw (fun y hy => by simpa [value_jet] using (hmeet y hy).2)
      ho hx (fun y hy => (hmeet y hy).1) hg hsym ⟨x, hxU⟩

/-- Restrict a coordinate tensor `m : R q → Mat q` to an open submanifold `V : Opens (R q)`. -/
def openTensor (V : TopologicalSpace.Opens (R q)) (m : R q → Mat q) : Tensors q V :=
  fun _ => m

private lemma opens_chart_eq {V : TopologicalSpace.Opens (R q)} (hne : Nonempty V)
    (c : Chart q V) :
    c.val = (OpenPartialHomeomorph.refl (R q)).subtypeRestr hne := by
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.chart_eq hne c.property
  rw [hx, chartAt_self_eq]

private lemma opens_chart_target {V : TopologicalSpace.Opens (R q)} (hne : Nonempty V)
    (c : Chart q V) :
    c.val.target = (V : Set (R q)) := by
  rw [opens_chart_eq hne c]
  ext z
  simp [OpenPartialHomeomorph.subtypeRestr]

private lemma opens_chart_apply {V : TopologicalSpace.Opens (R q)} (hne : Nonempty V)
    (c : Chart q V) (x : V) :
    c.val x = x.val := by
  rw [opens_chart_eq hne c]; rfl

private lemma opens_jac_eq {V : TopologicalSpace.Opens (R q)} (hne : Nonempty V)
    (c d : Chart q V) {x : R q} (hx : x ∈ c.val.target) (i a : Fin q) :
    J c d x i a = if a = i then 1 else 0 := by
  have hev : (d.val ∘ c.val.symm) =ᶠ[𝓝 x] id := by
    have hopen : IsOpen c.val.target := c.val.open_target
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hcd : d.val = c.val := (opens_chart_eq hne d).trans (opens_chart_eq hne c).symm
    rw [Function.comp_apply, hcd, c.val.right_inv hy]; rfl
  rw [J, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, basisVector, Pi.single_apply]

/-- `openTensor V m` is a smooth pseudo-metric on `V : Opens (R q)` whenever `m` is smooth,
symmetric, and nondegenerate on `V`. -/
theorem openTensor_pseudoMetric {V : TopologicalSpace.Opens (R q)} [Nonempty V]
    {m : R q → Mat q} (hcd : ContDiffOn ℝ ∞ m (V : Set (R q)))
    (hsym : ∀ z ∈ (V : Set (R q)), ∀ i j, m z i j = m z j i)
    (hnd : ∀ z ∈ (V : Set (R q)), ∀ u, (∀ v, contract (m z) u v = 0) → u = 0) :
    PseudoMetric (openTensor V m) := by
  have hne : Nonempty V := inferInstance
  refine ⟨⟨fun c => ?_, fun c x hx i j => ?_, fun c d x hx _ i j => ?_⟩, fun d z hz u hu => ?_⟩
  · rw [opens_chart_target hne c]; exact hcd
  · rw [opens_chart_target hne c] at hx; exact hsym x hx i j
  · have hcd_eq : d.val = c.val := (opens_chart_eq hne d).trans (opens_chart_eq hne c).symm
    have hval : d.val (c.val.symm x) = x := by rw [hcd_eq, c.val.right_inv hx]
    simp only [openTensor, hval, opens_jac_eq hne c d hx]
    simp [ite_mul, mul_ite]
  · rw [opens_chart_target hne d] at hz; exact hnd z hz u hu

/-- Given `Works n hm V` on a nonempty open `V : Opens (R q)` and any `m'` agreeing with `m`
on `V`, `Generic ∧ Inverts` holds unconditionally on the open submanifold `V` for EVERY
smooth `n`-manifold `M`. -/
theorem works_submanifold_inverts
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {V : TopologicalSpace.Opens (R q)} [Nonempty V]
    {m m' : R q → Mat q} (hm : Metric m) (hW : Works n hm (V : Set (R q)))
    (hag : ∀ z ∈ (V : Set (R q)), m z = m' z) :
    ∃ U : Set (M → V), Generic n q U ∧ Curved.Inverts n (openTensor V m') U := by
  have hne : Nonempty V := inferInstance
  obtain ⟨A, hAw, hAd⟩ := hW
  obtain ⟨D⟩ := Cover.exists_cover q V
  have hpm : PseudoMetric (openTensor V m') := by
    refine openTensor_pseudoMetric ?_ ?_ ?_
    · exact hm.smooth.contDiffOn.congr fun z hz => (hag z hz).symm
    · intro z hz i j; rw [← hag z hz]; exact hm.sym z i j
    · intro z hz u hu; exact hm.nondegenerate z u fun v => by rw [hag z hz]; exact hu v
  let B : Atlas.Book n A.bound D (openTensor V m') :=
    { metric := fun _ => m
      agrees := fun j y _ => by
        have hyV : (D.chart j).val y ∈ (V : Set (R q)) := by
          rw [opens_chart_apply hne]; exact y.property
        filter_upwards [V.isOpen.mem_nhds hyV] with z hz
        exact hag z hz
      solver := fun j =>
        planChartSolver hm V.isOpen (D.compact_image j).isClosed
          (by
            rintro _ ⟨p, _, rfl⟩
            rw [opens_chart_apply hne]; exact p.property)
          A hAw hAd }
  exact Atlas.of_book M hpm.1 B

/-- **Unconditional regional Item 42 on `R^q`**: for ANY `0 < n, slots n < q`, ANY smooth
pseudo-Riemannian `Metric m` on `R^q` (no `FiniteAlgebra`, no analyticity, arbitrary signature),
and ANY nonempty open `W ⊆ R^q`, there exists a nonempty open submanifold `V ⊆ W` on which
`Generic ∧ Inverts` holds for EVERY smooth `n`-manifold `M`. -/
theorem local_submanifold_inverts
    (hn : 0 < n) (hq : slots n < q) {m : R q → Mat q} (hm : Metric m)
    {W : Set (R q)} (hW : IsOpen W) (hWne : W.Nonempty) :
    ∃ (V : TopologicalSpace.Opens (R q)) (_ : Nonempty V),
      (V : Set (R q)) ⊆ W ∧
      ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
        ∃ U : Set (M → V), Generic n q U ∧ Curved.Inverts n (openTensor V m) U := by
  obtain ⟨Vset, hVW, hVopen, hVne, hWorks⟩ := local_program hm hn hq hW hWne
  let V : TopologicalSpace.Opens (R q) := ⟨Vset, hVopen⟩
  have : Nonempty V := ⟨⟨hVne.choose, hVne.choose_spec⟩⟩
  exact ⟨V, inferInstance, hVW, fun M _ _ _ _ _ _ =>
    works_submanifold_inverts M hm hWorks fun _ _ => rfl⟩

private lemma nondegenerate_iff_det_ne_zero {A : Mat q}
    (hsym : ∀ i j, A i j = A j i) :
    (∀ u : R q, (∀ v : R q, contract A u v = 0) → u = 0) ↔ Matrix.det A ≠ 0 := by
  have hmulVec_iff (u : R q) :
      (∀ v : R q, contract A u v = 0) ↔ Matrix.mulVec A u = 0 := by
    constructor
    · intro h
      funext a
      have ha := h (basisVector a)
      simp only [contract, basisVector, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ha
      change ∑ b, A a b * u b = 0
      convert ha using 1
      refine Finset.sum_congr rfl fun b _ => by rw [hsym a b]
    · intro h v
      have h' : ∀ a, ∑ b, A a b * u b = 0 := fun a => congrFun h a
      calc contract A u v = ∑ a, ∑ b, A a b * u a * v b := rfl
        _ = ∑ b, (∑ a, A b a * u a) * v b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [hsym a b]
        _ = ∑ b, 0 * v b := Finset.sum_congr rfl fun b _ => by rw [h' b]
        _ = 0 := by simp
  constructor
  · intro h hdet
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hu_ne (h u ((hmulVec_iff u).mpr hu_mul))
  · intro hdet u hu
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet ((hmulVec_iff u).mp hu)

/-- Any smooth chart pseudo-metric `h d` (arbitrary signature) admits a global smooth `Metric m`
extension on all of `R^q` agreeing identically with `h d` on a nonempty open ball inside any
prescribed open neighborhood `W ⊆ d.val.target`. -/
theorem local_metric_extension
    {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N} (hh : PseudoMetric h) (d : Chart q N)
    {W : Set (R q)} (hW : IsOpen W) (hWd : W ⊆ d.val.target)
    {z₀ : R q} (hz₀ : z₀ ∈ W) :
    ∃ (r : ℝ) (m : R q → Mat q), 0 < r ∧ _root_.Metric.ball z₀ r ⊆ W ∧
      Metric m ∧ ∀ z ∈ _root_.Metric.ball z₀ r, m z = h d z := by
  classical
  let A₀ : Mat q := h d z₀
  have hz₀_t : z₀ ∈ d.val.target := hWd hz₀
  have hA₀_sym : ∀ i j, A₀ i j = A₀ j i := hh.1.2.1 d z₀ hz₀_t
  have hA₀_det : Matrix.det A₀ ≠ 0 :=
    (nondegenerate_iff_det_ne_zero hA₀_sym).mp (hh.2 d z₀ hz₀_t)
  have hdet_cont : Continuous (Matrix.det : Mat q → ℝ) :=
    Continuous.matrix_det continuous_id
  have hopen_nd : IsOpen {B : Mat q | Matrix.det B ≠ 0} :=
    isOpen_ne_fun hdet_cont continuous_const
  obtain ⟨ε, hε_pos, hε_ball⟩ := _root_.Metric.isOpen_iff.mp hopen_nd A₀ hA₀_det
  have hcont_at : ContinuousAt (h d) z₀ :=
    ((hh.1.1 d).continuousOn.continuousAt (d.val.open_target.mem_nhds hz₀_t))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := _root_.Metric.isOpen_iff.mp hW z₀ hz₀
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := _root_.Metric.continuousAt_iff.mp hcont_at ε hε_pos
  let r : ℝ := min r₁ r₂ / 3
  have hr_pos : 0 < r := by positivity
  have h2r_sub_W : _root_.Metric.ball z₀ (2 * r) ⊆ W := fun z hz =>
    hr₁_sub (lt_of_lt_of_le (_root_.Metric.mem_ball.mp hz) (by
      have : r ≤ r₁ / 3 := div_le_div_of_nonneg_right (min_le_left r₁ r₂) (by norm_num)
      linarith))
  have h2r_sub_det : ∀ z ∈ _root_.Metric.ball z₀ (2 * r), dist (h d z) A₀ < ε := fun z hz =>
    hr₂_sub (lt_of_lt_of_le (_root_.Metric.mem_ball.mp hz) (by
      have : r ≤ r₂ / 3 := div_le_div_of_nonneg_right (min_le_right r₁ r₂) (by norm_num)
      linarith))
  let χ : ContDiffBump z₀ := ⟨r, 3 * r / 2, hr_pos, by linarith⟩
  let m : R q → Mat q := fun z =>
    if z ∈ _root_.Metric.ball z₀ (2 * r) then (1 - χ z) • A₀ + χ z • h d z else A₀
  have hcd_m : ContDiff ℝ ∞ m := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : dist z z₀ < 7 * r / 4
    · have hzin : z ∈ _root_.Metric.ball z₀ (2 * r) := by rw [_root_.Metric.mem_ball]; linarith
      have hev : m =ᶠ[𝓝 z] fun y => (1 - χ y) • A₀ + χ y • h d y := by
        filter_upwards [_root_.Metric.isOpen_ball.mem_nhds hzin] with y hy
        dsimp only [m]; rw [ite_eq_left hy]
      have hcd_hd : ContDiffAt ℝ ∞ (h d) z :=
        (hh.1.1 d).contDiffAt (d.val.open_target.mem_nhds (hWd (h2r_sub_W hzin)))
      have hcd_rhs : ContDiffAt ℝ ∞ (fun y => (1 - χ y) • A₀ + χ y • h d y) z :=
        ((contDiffAt_const.sub χ.contDiff.contDiffAt).smul contDiffAt_const).add
          (χ.contDiff.contDiffAt.smul hcd_hd)
      exact hcd_rhs.congr_of_eventuallyEq hev
    · push Not at hz
      have hopen_out : IsOpen {y : R q | 3 * r / 2 < dist y z₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hmem_out : 3 * r / 2 < dist z z₀ := by linarith
      have hev : m =ᶠ[𝓝 z] fun _ => A₀ := by
        filter_upwards [hopen_out.mem_nhds hmem_out] with y hy
        have hχ0 : χ y = 0 := χ.zero_of_le_dist (le_of_lt hy)
        dsimp only [m]
        split_ifs <;> simp [hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsym_m (z : R q) (i j : Fin q) : m z i j = m z j i := by
    dsimp only [m]
    split_ifs with hz
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hA₀_sym i j, hh.1.2.1 d z (hWd (h2r_sub_W hz)) i j]
    · exact hA₀_sym i j
  have hnd_m (z : R q) : ∀ u, (∀ v, contract (m z) u v = 0) → u = 0 := by
    rw [nondegenerate_iff_det_ne_zero (hsym_m z)]
    dsimp only [m]
    split_ifs with hz
    · apply hε_ball
      rw [_root_.Metric.mem_ball, dist_eq_norm]
      have hdiff : ((1 - χ z) • A₀ + χ z • h d z) - A₀ = χ z • (h d z - A₀) := by
        ext i j; simp; ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg χ.nonneg]
      have h1 : χ z * ‖h d z - A₀‖ ≤ 1 * ‖h d z - A₀‖ :=
        mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
      have h2 : ‖h d z - A₀‖ < ε := by simpa [dist_eq_norm] using h2r_sub_det z hz
      linarith
    · exact hA₀_det
  refine ⟨r, m, hr_pos, (_root_.Metric.ball_subset_ball (by linarith)).trans h2r_sub_W,
    ⟨hcd_m, hsym_m, hnd_m⟩, fun z hz => ?_⟩
  have hz2 : z ∈ _root_.Metric.ball z₀ (2 * r) := _root_.Metric.ball_subset_ball (by linarith) hz
  have hχ1 : χ z = 1 := χ.one_of_mem_closedBall (_root_.Metric.ball_subset_closedBall hz)
  dsimp only [m]; rw [ite_eq_left hz2, hχ1]; simp

/-- **Unconditional open-dense regional Item 42 on ANY smooth pseudo-Riemannian manifold `(N^q, h)`**:
for EVERY `0 < n, slots n < q`, EVERY smooth pseudo-Riemannian manifold `(N^q, h)` of arbitrary
signature, EVERY chart `d : Chart q N`, and EVERY nonempty open `W ⊆ d.val.target`, there exists
a nonempty open `V : Opens (R q)` with `V ⊆ W` such that for EVERY smooth `n`-manifold `M`,
`Generic ∧ Inverts` holds unconditionally for `openTensor V (h d)` (i.e. `h` restricted to `V`)! -/
theorem manifold_chart_open_inverts
    (hn : 0 < n) (hq : slots n < q)
    {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N} (hh : PseudoMetric h) (d : Chart q N)
    {W : Set (R q)} (hW : IsOpen W) (hWne : W.Nonempty) (hWd : W ⊆ d.val.target) :
    ∃ (V : TopologicalSpace.Opens (R q)) (_ : Nonempty V),
      (V : Set (R q)) ⊆ W ∧
      ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
        ∃ U : Set (M → V), Generic n q U ∧ Curved.Inverts n (openTensor V (h d)) U := by
  obtain ⟨z₀, hz₀⟩ := hWne
  obtain ⟨r, m, hr_pos, hr_sub, hm, hag⟩ := local_metric_extension hh d hW hWd hz₀
  obtain ⟨Vset, hVball, hVopen, hVne, hWorks⟩ :=
    local_program hm hn hq _root_.Metric.isOpen_ball ⟨z₀, _root_.Metric.mem_ball_self hr_pos⟩
  let V : TopologicalSpace.Opens (R q) := ⟨Vset, hVopen⟩
  have : Nonempty V := ⟨⟨hVne.choose, hVne.choose_spec⟩⟩
  refine ⟨V, inferInstance, hVball.trans hr_sub, fun M _ _ _ _ _ _ =>
    works_submanifold_inverts M hm hWorks fun z hz => hag z (hVball hz)⟩

/-- **Global density on any smooth pseudo-Riemannian manifold `(N^q, h)`**:
the set of points `y ∈ N` possessing an open chart neighborhood `V ⊆ d.val.target` (with
`d.val y ∈ V`) on which `Generic ∧ Inverts` holds for `h` across ALL smooth `n`-manifolds `M`
is **open and dense** in `N`, for EVERY `0 < n, slots n < q` and EVERY smooth `PseudoMetric h`! -/
theorem manifold_regular_region_dense
    (hn : 0 < n) (hq : slots n < q)
    {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N} (hh : PseudoMetric h) :
    let Ω : Set N :=
      {y : N | ∃ (d : Chart q N) (V : TopologicalSpace.Opens (R q)) (_ : Nonempty V),
        y ∈ d.val.source ∧ d.val y ∈ (V : Set (R q)) ∧ (V : Set (R q)) ⊆ d.val.target ∧
        ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M]
          [SecondCountableTopology M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
          ∃ U : Set (M → V), Generic n q U ∧ Curved.Inverts n (openTensor V (h d)) U}
    IsOpen Ω ∧ Dense Ω := by
  intro Ω
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨d, V, hVne, hysrc, hyv, hVt, hInv⟩
    have hopen : IsOpen (d.val.source ∩ d.val ⁻¹' (V : Set (R q))) :=
      d.val.continuousOn.isOpen_inter_preimage d.val.open_source V.isOpen
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨hysrc, hyv⟩) ?_
    rintro p ⟨hpsrc, hpv⟩
    exact ⟨d, V, hVne, hpsrc, hpv, hVt, hInv⟩
  · rw [dense_iff_inter_open]
    intro O hO ⟨y₀, hy₀⟩
    let d : Chart q N := ⟨chartAt (R q) y₀, chart_mem_atlas _ _⟩
    let W : Set (R q) := d.val '' (O ∩ d.val.source)
    have hWopen : IsOpen W :=
      d.val.isOpen_image_of_subset_source (hO.inter d.val.open_source) inter_subset_right
    have hWne : W.Nonempty := ⟨d.val y₀, y₀, ⟨hy₀, mem_chart_source (R q) y₀⟩, rfl⟩
    have hWd : W ⊆ d.val.target := by
      rintro _ ⟨p, hp, rfl⟩; exact d.val.map_source hp.2
    obtain ⟨V, hVne, hVW, hInv⟩ := manifold_chart_open_inverts hn hq hh d hWopen hWne hWd
    have ⟨⟨z, hzV⟩⟩ := hVne
    obtain ⟨p, ⟨hpO, hpsrc⟩, hpz⟩ := hVW hzV
    refine ⟨p, hpO, d, V, hVne, hpsrc, hpz.symm ▸ hzV, hVW.trans hWd, hInv⟩

end Gromov.Curved.Conormal.Region
end
