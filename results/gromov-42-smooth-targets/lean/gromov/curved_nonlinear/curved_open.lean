module

public import gromov.curved_nonlinear.curved_machine
public import gromov.curved.atlas_rebase
public import gromov.curved.atlas_plan
public import gromov.cut
public import gromov.round

@[expose] public section

/-! Curved-target smooth local openness (`CurvedLocallyOpen`):
1. Pullback smoothness, chart-independence, and germ congruence.
2. Jet-matching bridge `chartMachine`: turns any `Curved.Generic n q U ∧ Curved.Inverts n h U`
   into a position-dependent `CurvedMachine n (h d) (max a b)` on every chart pair `(c, d)`.
3. Curved chart transfer via `Curved.Atlas.rebase_smooth`, disjoint-batch `(n + 2)`-color
   curved patching (`curvedPlace`, `curvedBatch`, `curved_rounds`), and the main theorem
   `curved_locally_open`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash Gromov.Patching
open Gromov.Curved (value value_jet)

namespace Gromov.CurvedNonlinear

variable {n q k m : ℕ} {M N : Type}
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (R n) M] [ChartedSpace (R q) N]

/-! ### 1. Pullback chart-independence, smoothness, and germ congruence -/

/-- Pullback of `h` along `f` agrees with `Curved.induced (h d) (inCharts f c d)` in any chart pair. -/
lemma pullback_eq_inCharts
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {f : M → N} (hh : SmoothTensor h) (hf : Curved.Smooth n q f)
    (c : Chart n M) (d : Chart q N) {x : R n} (hx : x ∈ Curved.domain f c d) :
    pullback h f c x = Curved.induced (h d) (Curved.inCharts f c d) x := by
  let p := c.val.symm x
  let e : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
  have hpe : f p ∈ e.val.source := mem_chart_source (R q) (f p)
  have hpd : f p ∈ d.val.source := hx.2
  have hxe : x ∈ Curved.domain f c e := ⟨hx.1, hpe⟩
  have hdo : d.val (f p) ∈ overlap d e :=
    ⟨d.val.map_source hpd, by rw [mem_preimage, d.val.left_inv hpd]; exact hpe⟩
  have hev : Curved.inCharts f c e =ᶠ[𝓝 x] changeCoord d e ∘ Curved.inCharts f c d := by
    filter_upwards [(Curved.Atlas.dom_open hf c d).eventually_mem hx] with y hy
    change e.val (f (c.val.symm y)) = e.val (d.val.symm (d.val (f (c.val.symm y))))
    rw [d.val.left_inv hy.2]
  have hdiff_cd : DifferentiableAt ℝ (Curved.inCharts f c d) x :=
    (Curved.Atlas.reg hf hx).atPt.differentiableAt (by simp)
  have hdiff_ch : DifferentiableAt ℝ (changeCoord d e) (Curved.inCharts f c d x) :=
    (change_smooth hdo).differentiableAt (by simp)
  have hfd : fderiv ℝ (Curved.inCharts f c e) x =
      (fderiv ℝ (changeCoord d e) (Curved.inCharts f c d x)).comp
        (fderiv ℝ (Curved.inCharts f c d) x) := by
    rw [hev.fderiv_eq, fderiv_comp x hdiff_ch hdiff_cd]
  have hvec (v : R q) (a : Fin q) :
      fderiv ℝ (changeCoord d e) (d.val (f p)) v a = ∑ r : Fin q, J d e (d.val (f p)) r a * v r := by
    have hv : v = ∑ r : Fin q, v r • basisVector r := by
      funext r
      simp [basisVector, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [mul_comm]; rfl
  funext i l
  change Curved.induced (h e) (Curved.inCharts f c e) x i l =
    Curved.induced (h d) (Curved.inCharts f c d) x i l
  simp only [Curved.induced, Curved.contract, hfd, ContinuousLinearMap.comp_apply]
  have hcov := hh.2.2 d e (d.val (f p)) hdo.1 hdo.2
  have hde : changeCoord d e (d.val (f p)) = e.val (f p) := by
    change e.val (d.val.symm (d.val (f p))) = e.val (f p)
    rw [d.val.left_inv hpd]
  have h_ic : Curved.inCharts f c d x = d.val (f p) := rfl
  have h_ie : Curved.inCharts f c e x = e.val (f p) := rfl
  rw [h_ic, h_ie]
  let u := fderiv ℝ (Curved.inCharts f c d) x (basisVector i)
  let v := fderiv ℝ (Curved.inCharts f c d) x (basisVector l)
  change (∑ a : Fin q, ∑ b : Fin q, h e (e.val (f p)) a b *
      fderiv ℝ (changeCoord d e) (d.val (f p)) u a *
      fderiv ℝ (changeCoord d e) (d.val (f p)) v b) =
    ∑ r : Fin q, ∑ s : Fin q, h d (d.val (f p)) r s * u r * v s
  have hcov' (r s : Fin q) : h d (d.val (f p)) r s =
      ∑ a : Fin q, ∑ b : Fin q, J d e (d.val (f p)) r a * J d e (d.val (f p)) s b *
        h e (e.val (f p)) a b := by
    rw [hcov r s, d.val.left_inv hpd]
  simp_rw [hcov', hvec, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Pullback of a smooth symmetric 2-tensor along a smooth map is a `SmoothTensor`. -/
theorem pullback_smooth
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {f : M → N} (hh : SmoothTensor h) (hf : Curved.Smooth n q f) :
    SmoothTensor (n := n) (pullback h f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c x hx
    let d : Chart q N := ⟨chartAt (R q) (f (c.val.symm x)), chart_mem_atlas _ _⟩
    have hdom : x ∈ Curved.domain f c d := ⟨hx, mem_chart_source (R q) (f (c.val.symm x))⟩
    have hev : pullback h f c =ᶠ[𝓝 x] Curved.induced (h d) (Curved.inCharts f c d) := by
      filter_upwards [(Curved.Atlas.dom_open hf c d).eventually_mem hdom] with y hy
      exact pullback_eq_inCharts hh hf c d hy
    have hh_reg : Reg (h d) (Curved.inCharts f c d x) :=
      (d.val.open_target.eventually_mem (d.val.map_source hdom.2)).mono fun z hz =>
        (hh.1 d).contDiffAt (d.val.open_target.mem_nhds hz)
    have hreg := reg_induced hh_reg (Curved.Atlas.reg hf hdom)
    exact (hreg.atPt.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro c x hx i l
    let d : Chart q N := ⟨chartAt (R q) (f (c.val.symm x)), chart_mem_atlas _ _⟩
    have hdom : x ∈ Curved.domain f c d := ⟨hx, mem_chart_source (R q) (f (c.val.symm x))⟩
    exact induced_symm (hh.2.1 d _ (d.val.map_source hdom.2)) i l
  · intro c a x hxc hxa i l
    have hov : x ∈ overlap c a := ⟨hxc, hxa⟩
    let d : Chart q N := ⟨chartAt (R q) (f (c.val.symm x)), chart_mem_atlas _ _⟩
    have hdom_c : x ∈ Curved.domain f c d := ⟨hxc, mem_chart_source (R q) (f (c.val.symm x))⟩
    have hdom_a : changeCoord c a x ∈ Curved.domain f a d := by
      refine ⟨a.val.map_source hxa, ?_⟩
      change f (a.val.symm (a.val (c.val.symm x))) ∈ d.val.source
      rw [a.val.left_inv hxa]
      exact hdom_c.2
    rw [pullback_eq_inCharts hh hf c d hdom_c]
    change Curved.induced (h d) (Curved.inCharts f c d) x i l =
      ∑ r, ∑ s, J c a x i r * J c a x l s * pullback h f a (changeCoord c a x) r s
    have hpb_a : ∀ s m', pullback h f a (changeCoord c a x) s m' =
        Curved.induced (h d) (Curved.inCharts f a d) (changeCoord c a x) s m' :=
      fun s m' => congrFun (congrFun (pullback_eq_inCharts hh hf a d hdom_a) s) m'
    simp_rw [hpb_a]
    have hev : Curved.inCharts f c d =ᶠ[𝓝 x] Curved.inCharts f a d ∘ changeCoord c a := by
      filter_upwards [(overlap_open c a).eventually_mem hov] with y hy
      change d.val (f (c.val.symm y)) = d.val (f (a.val.symm (a.val (c.val.symm y))))
      rw [a.val.left_inv hy.2]
    have hdiff_ch : DifferentiableAt ℝ (changeCoord c a) x :=
      (change_smooth hov).differentiableAt (by simp)
    have hdiff_a : DifferentiableAt ℝ (Curved.inCharts f a d) (changeCoord c a x) :=
      (Curved.Atlas.reg hf hdom_a).atPt.differentiableAt (by simp)
    have hfd : fderiv ℝ (Curved.inCharts f c d) x =
        (fderiv ℝ (Curved.inCharts f a d) (changeCoord c a x)).comp
          (fderiv ℝ (changeCoord c a) x) := by
      rw [hev.fderiv_eq, fderiv_comp x hdiff_a hdiff_ch]
    have hval : Curved.inCharts f c d x = Curved.inCharts f a d (changeCoord c a x) :=
      hev.eq_of_nhds
    have hbasis (r : Fin n) : fderiv ℝ (changeCoord c a) x (basisVector r) =
        ∑ s : Fin n, J c a x r s • basisVector s := by
      funext s
      simp [J, changeCoord, basisVector, Pi.single_apply]
    simp only [Curved.induced, Curved.contract, hval, hfd, ContinuousLinearMap.comp_apply,
      hbasis, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext p1
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    conv_lhs =>
      arg 2; ext p1
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring

/-- Pullback depends only on the germ of `f` at `c.val.symm x`. -/
lemma pullback_congr_germ
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {f g : M → N} (hh : SmoothTensor h)
    (hf : Curved.Smooth n q f) (hg : Curved.Smooth n q g)
    {c : Chart n M} {x : R n} (hx : x ∈ c.val.target) (he : f =ᶠ[𝓝 (c.val.symm x)] g) :
    pullback h f c x = pullback h g c x := by
  let d : Chart q N := ⟨chartAt (R q) (f (c.val.symm x)), chart_mem_atlas _ _⟩
  have hfx : f (c.val.symm x) = g (c.val.symm x) := he.eq_of_nhds
  have hdom_f : x ∈ Curved.domain f c d := ⟨hx, mem_chart_source (R q) _⟩
  have hdom_g : x ∈ Curved.domain g c d :=
    ⟨hx, show g (c.val.symm x) ∈ d.val.source by rw [← hfx]; exact mem_chart_source (R q) _⟩
  rw [pullback_eq_inCharts hh hf c d hdom_f, pullback_eq_inCharts hh hg c d hdom_g]
  have hic : Curved.inCharts f c d =ᶠ[𝓝 x] Curved.inCharts g c d := by
    have htend : Tendsto c.val.symm (𝓝 x) (𝓝 (c.val.symm x)) :=
      (c.val.symm.continuousAt hx).tendsto
    filter_upwards [he.comp_tendsto htend] with y hy
    exact congrArg d.val hy
  have hval : Curved.inCharts f c d x = Curved.inCharts g c d x := hic.eq_of_nhds
  funext i l
  simp only [Curved.induced, hval, hic.fderiv_eq]

/-! ### 2. Local bump extensions for maps and tensors, and the `chartMachine` bridge -/

/-- Bump-extend a locally smooth chart map `X : R n → R q` near `x ∈ c.target`, `X x ∈ d.target`
to a global smooth map `g₀ : M → N` agreeing with `d⁻¹ ∘ X ∘ c` near `c⁻¹ x`. -/
lemma bumpExtendMap
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    (c : Chart n M) (d : Chart q N) {X : R n → R q} {x : R n}
    (hX : Reg X x) (hxc : x ∈ c.val.target) (hXd : X x ∈ d.val.target) :
    ∃ g₀ : M → N, Curved.Smooth n q g₀ ∧ g₀ (c.val.symm x) ∈ d.val.source ∧
      Curved.inCharts g₀ c d =ᶠ[𝓝 x] X := by
  classical
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (d.val.open_target.mem_nhds hXd)
  obtain ⟨U, hUopen, hxU, hUX⟩ := hX.openSet
  have hnhds : U ∩ c.val.target ∩ X ⁻¹' Metric.ball (X x) r₂ ∈ 𝓝 x :=
    inter_mem (inter_mem (hUopen.mem_nhds hxU) (c.val.open_target.mem_nhds hxc))
      (hX.atPt.continuousAt (Metric.ball_mem_nhds (X x) hr₂))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hnhds
  let χ : ContDiffBump x := ⟨r₁ / 4, r₁ / 2, by linarith, by linarith⟩
  let X_ext : R n → R q := fun y =>
    if y ∈ Metric.ball x r₁ then (1 - χ y) • X x + χ y • X y else X x
  have hXext_ball (y : R n) : X_ext y ∈ Metric.ball (X x) r₂ := by
    unfold X_ext
    split
    · rename_i hy
      exact convex_ball (X x) r₂ (Metric.mem_ball_self hr₂) (hball₁ hy).2
        (sub_nonneg.mpr χ.le_one) χ.nonneg (sub_add_cancel _ _)
    · exact Metric.mem_ball_self hr₂
  have hXext_target (y : R n) : X_ext y ∈ d.val.target := hball₂ (hXext_ball y)
  have hXext_out (y : R n) (hy : y ∉ Metric.closedBall x (r₁ / 2)) : X_ext y = X x := by
    unfold X_ext
    split
    · have h0 : χ y = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge (mt Metric.mem_closedBall.mpr hy)))
      simp [h0]
    · rfl
  have hXext_smooth : ContDiff ℝ ∞ X_ext := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ Metric.ball x r₁
    · have hev : X_ext =ᶠ[𝓝 y] fun z => (1 - χ z) • X x + χ z • X z := by
        filter_upwards [Metric.isOpen_ball.eventually_mem hy] with z hz
        exact ite_eq_left hz
      have hcd : ContDiffAt ℝ ∞ (fun z => (1 - χ z) • X x + χ z • X z) y :=
        ((contDiffAt_const.sub χ.contDiff.contDiffAt).smul contDiffAt_const).add
          (χ.contDiff.contDiffAt.smul (hUX.contDiffAt (hUopen.mem_nhds (hball₁ hy).1.1)))
      exact hcd.congr_of_eventuallyEq hev
    · have hy' : y ∉ Metric.closedBall x (r₁ / 2) := fun h =>
        hy (Metric.closedBall_subset_ball (by linarith) h)
      have hev : X_ext =ᶠ[𝓝 y] fun _ => X x := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.eventually_mem hy'] with z hz
        exact hXext_out z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let K_M : Set M := c.val.symm '' Metric.closedBall x (r₁ / 2)
  have hKM_sub_t : Metric.closedBall x (r₁ / 2) ⊆ c.val.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans (fun y hy => (hball₁ hy).1.2)
  have hKM_comp : IsCompact K_M :=
    (isCompact_closedBall x (r₁ / 2)).image_of_continuousOn (c.val.symm.continuousOn.mono hKM_sub_t)
  have hKM_sub : K_M ⊆ c.val.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.val.map_target (hKM_sub_t hy)
  let g₀ : M → N := fun p => if p ∈ c.val.source then d.val.symm (X_ext (c.val p)) else d.val.symm (X x)
  have hg₀_out (p : M) (hp : p ∉ K_M) : g₀ p = d.val.symm (X x) := by
    unfold g₀
    split
    · rename_i hpc
      have hc_not : c.val p ∉ Metric.closedBall x (r₁ / 2) := fun h =>
        hp ⟨c.val p, h, c.val.left_inv hpc⟩
      rw [hXext_out (c.val p) hc_not]
    · rfl
  have hg₀_cont : Continuous g₀ := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ c.val.source
    · have hev : g₀ =ᶠ[𝓝 p] fun q => d.val.symm (X_ext (c.val q)) := by
        filter_upwards [c.val.open_source.eventually_mem hp] with q hq
        exact ite_eq_left hq
      have hc1 : ContinuousAt (fun q => d.val.symm (X_ext (c.val q))) p :=
        (d.val.symm.continuousAt (hXext_target (c.val p))).comp (f := fun q => X_ext (c.val q))
          ((hXext_smooth.continuous.continuousAt (x := c.val p)).comp (c.val.continuousAt hp))
      exact hc1.congr hev.symm
    · have hp' : p ∉ K_M := fun h => hp (hKM_sub h)
      have hev : g₀ =ᶠ[𝓝 p] fun _ => d.val.symm (X x) := by
        filter_upwards [hKM_comp.isClosed.isOpen_compl.eventually_mem hp'] with q hq
        exact hg₀_out q hq
      exact continuousAt_const.congr hev.symm
  have hg₀_smooth : Curved.Smooth n q g₀ := by
    refine ⟨hg₀_cont, fun a e => ?_⟩
    intro u hu
    by_cases hpc : a.val.symm u ∈ c.val.source
    · have hov : u ∈ overlap a c := ⟨hu.1, hpc⟩
      have hev : Curved.inCharts g₀ a e =ᶠ[𝓝 u]
          fun y => changeCoord d e (X_ext (changeCoord a c y)) := by
        filter_upwards [(overlap_open a c).eventually_mem hov] with y hy
        change e.val (g₀ (a.val.symm y)) = e.val (d.val.symm (X_ext (c.val (a.val.symm y))))
        rw [show g₀ (a.val.symm y) = d.val.symm (X_ext (c.val (a.val.symm y))) from ite_eq_left hy.2]
      have hde_ov : X_ext (changeCoord a c u) ∈ overlap d e := by
        refine ⟨hXext_target _, ?_⟩
        change d.val.symm (X_ext (c.val (a.val.symm u))) ∈ e.val.source
        rw [← show g₀ (a.val.symm u) = d.val.symm (X_ext (c.val (a.val.symm u))) from ite_eq_left hpc]
        exact hu.2
      have hcd : ContDiffAt ℝ ∞ (fun y => changeCoord d e (X_ext (changeCoord a c y))) u :=
        (change_smooth hde_ov).comp (f := fun y => X_ext (changeCoord a c y)) u
          (hXext_smooth.contDiffAt.comp u (change_smooth hov))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hp' : a.val.symm u ∉ K_M := fun h => hpc (hKM_sub h)
      have hev : Curved.inCharts g₀ a e =ᶠ[𝓝 u] fun _ => e.val (d.val.symm (X x)) := by
        have htend : Tendsto a.val.symm (𝓝 u) (𝓝 (a.val.symm u)) :=
          (a.val.symm.continuousAt hu.1).tendsto
        filter_upwards [htend.eventually (hKM_comp.isClosed.isOpen_compl.eventually_mem hp')] with y hy
        change e.val (g₀ (a.val.symm y)) = e.val (d.val.symm (X x))
        rw [hg₀_out _ hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hg₀_src : g₀ (c.val.symm x) ∈ d.val.source := by
    rw [show g₀ (c.val.symm x) = d.val.symm (X_ext (c.val (c.val.symm x))) from
        ite_eq_left (c.val.map_target hxc)]
    exact d.val.map_target (hXext_target _)
  have hg₀_germ : Curved.inCharts g₀ c d =ᶠ[𝓝 x] X := by
    filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < r₁ / 4 by linarith)] with y hy
    have hy1 : y ∈ Metric.ball x r₁ := Metric.ball_subset_ball (by linarith) hy
    have hyt : y ∈ c.val.target := (hball₁ hy1).1.2
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hxe : X_ext y = X y := by
      rw [show X_ext y = (1 - χ y) • X x + χ y • X y from ite_eq_left hy1, hχ1]
      simp
    change d.val (g₀ (c.val.symm y)) = X y
    rw [show g₀ (c.val.symm y) = d.val.symm (X_ext (c.val (c.val.symm y))) from
        ite_eq_left (c.val.map_target hyt),
      c.val.right_inv hyt, d.val.right_inv (hXext_target y), hxe]
  exact ⟨g₀, hg₀_smooth, hg₀_src, hg₀_germ⟩

/-- Bump-extend a locally smooth symmetric tensor `t : R n → Mat n` near `x ∈ c.target`
to a global `SmoothTensor T : Tensors n M` with `T c =ᶠ[𝓝 x] t`. -/
lemma bumpExtendTensor
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (c : Chart n M) {t : R n → Mat n} {x : R n}
    (ht : Reg t x) (hs : ∀ᶠ y in 𝓝 x, ∀ i l, t y i l = t y l i) (hxc : x ∈ c.val.target) :
    ∃ T : Tensors n M, SmoothTensor T ∧ T c =ᶠ[𝓝 x] t := by
  classical
  obtain ⟨U, hUopen, hxU, hUt⟩ := ht.openSet
  have hnhds : U ∩ c.val.target ∩ {y | ∀ i l, t y i l = t y l i} ∈ 𝓝 x :=
    inter_mem (inter_mem (hUopen.mem_nhds hxU) (c.val.open_target.mem_nhds hxc)) hs
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hnhds
  let χ : ContDiffBump x := ⟨r₁ / 4, r₁ / 2, by linarith, by linarith⟩
  let t₀ : R n → Mat n := fun y => if y ∈ Metric.ball x r₁ then χ y • t y else 0
  have ht₀_out (y : R n) (hy : y ∉ Metric.closedBall x (r₁ / 2)) : t₀ y = 0 := by
    unfold t₀
    split
    · have h0 : χ y = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge (mt Metric.mem_closedBall.mpr hy)))
      simp [h0]
    · rfl
  have ht₀_symm (y : R n) (i l : Fin n) : t₀ y i l = t₀ y l i := by
    unfold t₀
    split
    · rename_i hy
      simp only [Pi.smul_apply, smul_eq_mul, (hball₁ hy).2 i l]
    · rfl
  have ht₀_smooth : ContDiff ℝ ∞ t₀ := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ Metric.ball x r₁
    · have hev : t₀ =ᶠ[𝓝 y] fun z => χ z • t z := by
        filter_upwards [Metric.isOpen_ball.eventually_mem hy] with z hz
        exact ite_eq_left hz
      exact (χ.contDiff.contDiffAt.smul (hUt.contDiffAt (hUopen.mem_nhds (hball₁ hy).1.1))).congr_of_eventuallyEq hev
    · have hy' : y ∉ Metric.closedBall x (r₁ / 2) := fun h =>
        hy (Metric.closedBall_subset_ball (by linarith) h)
      have hev : t₀ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.eventually_mem hy'] with z hz
        exact ht₀_out z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let K_M : Set M := c.val.symm '' Metric.closedBall x (r₁ / 2)
  have hKM_sub_t : Metric.closedBall x (r₁ / 2) ⊆ c.val.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans (fun y hy => (hball₁ hy).1.2)
  have hKM_comp : IsCompact K_M :=
    (isCompact_closedBall x (r₁ / 2)).image_of_continuousOn (c.val.symm.continuousOn.mono hKM_sub_t)
  have hKM_sub : K_M ⊆ c.val.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.val.map_target (hKM_sub_t hy)
  let T : Tensors n M := fun a u i l =>
    if u ∈ overlap a c then
      ∑ r : Fin n, ∑ s : Fin n, J a c u i r * J a c u l s * t₀ (changeCoord a c u) r s
    else 0
  have hT_out (a : Chart n M) {u : R n} (hu : u ∈ a.val.target) (hp : a.val.symm u ∉ K_M) :
      T a u = 0 := by
    funext i l
    unfold T
    split
    · rename_i hov
      have hnot : changeCoord a c u ∉ Metric.closedBall x (r₁ / 2) := fun h =>
        hp ⟨changeCoord a c u, h, c.val.left_inv hov.2⟩
      simp [ht₀_out _ hnot]
    · rfl
  have hJ_smooth (a : Chart n M) {u : R n} (hov : u ∈ overlap a c) (i r : Fin n) :
      ContDiffAt ℝ ∞ (fun y => J a c y i r) u := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (changeCoord a c)) u :=
      (change_smooth hov).fderiv_right (m := ∞) (by simp)
    have hev : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (changeCoord a c) y (basisVector i)) u :=
      hfd.clm_apply contDiffAt_const
    exact (contDiffAt_pi.mp hev) r
  have hT_smooth : SmoothTensor T := by
    refine ⟨?_, ?_, ?_⟩
    · intro a u hu
      by_cases hp : a.val.symm u ∈ c.val.source
      · have hov : u ∈ overlap a c := ⟨hu, hp⟩
        have hev : T a =ᶠ[𝓝 u] fun y i l =>
            ∑ r : Fin n, ∑ s : Fin n, J a c y i r * J a c y l s * t₀ (changeCoord a c y) r s := by
          filter_upwards [(overlap_open a c).eventually_mem hov] with y hy
          funext i l
          exact ite_eq_left hy
        have hcd : ContDiffAt ℝ ∞ (fun y i l =>
            ∑ r : Fin n, ∑ s : Fin n, J a c y i r * J a c y l s * t₀ (changeCoord a c y) r s) u := by
          refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun l => ?_
          refine ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ => ?_
          have htc : ContDiffAt ℝ ∞ (fun y => t₀ (changeCoord a c y) r s) u :=
            (contDiffAt_pi.mp (contDiffAt_pi.mp (ht₀_smooth.contDiffAt.comp u (change_smooth hov)) r)) s
          exact ((hJ_smooth a hov i r).mul (hJ_smooth a hov l s)).mul htc
        exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
      · have hp' : a.val.symm u ∉ K_M := fun h => hp (hKM_sub h)
        have hev : T a =ᶠ[𝓝 u] 0 := by
          have htend : Tendsto a.val.symm (𝓝 u) (𝓝 (a.val.symm u)) :=
            (a.val.symm.continuousAt hu).tendsto
          filter_upwards [a.val.open_target.eventually_mem hu,
            htend.eventually (hKM_comp.isClosed.isOpen_compl.eventually_mem hp')] with y hy hyn
          exact hT_out a hy hyn
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · intro a u _ i l
      unfold T
      split
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
        rw [ht₀_symm]; ring
      · rfl
    · intro a a' u hua hua' i l
      have hov_aa' : u ∈ overlap a a' := ⟨hua, hua'⟩
      by_cases hpc : a.val.symm u ∈ c.val.source
      · have hov_ac : u ∈ overlap a c := ⟨hua, hpc⟩
        have hov_a'c : changeCoord a a' u ∈ overlap a' c := by
          refine ⟨a'.val.map_source hua', ?_⟩
          change a'.val.symm (a'.val (a.val.symm u)) ∈ c.val.source
          rw [a'.val.left_inv hua']
          exact hpc
        have hch_eq : changeCoord a' c (changeCoord a a' u) = changeCoord a c u := by
          change c.val (a'.val.symm (a'.val (a.val.symm u))) = c.val (a.val.symm u)
          rw [a'.val.left_inv hua']
        have hch_germ : changeCoord a c =ᶠ[𝓝 u] changeCoord a' c ∘ changeCoord a a' := by
          filter_upwards [(overlap_open a a').eventually_mem hov_aa'] with y hy
          change c.val (a.val.symm y) = c.val (a'.val.symm (a'.val (a.val.symm y)))
          rw [a'.val.left_inv hy.2]
        have hJ_chain (p1 r1 : Fin n) :
            J a c u p1 r1 = ∑ s1 : Fin n, J a a' u p1 s1 * J a' c (changeCoord a a' u) s1 r1 := by
          have hfd := hch_germ.fderiv_eq.trans
            (fderiv_comp u ((change_smooth hov_a'c).differentiableAt (by simp))
              ((change_smooth hov_aa').differentiableAt (by simp)))
          have hbasis : fderiv ℝ (changeCoord a a') u (basisVector p1) =
              ∑ s1 : Fin n, J a a' u p1 s1 • basisVector s1 := by
            funext s1; simp [J, changeCoord, basisVector, Pi.single_apply]
          change fderiv ℝ (changeCoord a c) u (basisVector p1) r1 = _
          rw [hfd, ContinuousLinearMap.comp_apply, hbasis, map_sum]
          simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rfl
        change T a u i l = ∑ p1, ∑ p2, J a a' u i p1 * J a a' u l p2 * T a' (changeCoord a a' u) p1 p2
        simp only [T, hov_ac, hov_a'c, ↓reduceIte, hch_eq, hJ_chain, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext r
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        conv_lhs =>
          arg 2; ext r
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      · have hov_ac : u ∉ overlap a c := fun h => hpc h.2
        have hov_a'c : changeCoord a a' u ∉ overlap a' c := fun h => by
          have h2 : a'.val.symm (a'.val (a.val.symm u)) ∈ c.val.source := h.2
          rw [a'.val.left_inv hua'] at h2
          exact hpc h2
        change T a u i l = ∑ p1, ∑ p2, J a a' u i p1 * J a a' u l p2 * T a' (changeCoord a a' u) p1 p2
        simp [T, hov_ac, hov_a'c]
  have hT_germ : T c =ᶠ[𝓝 x] t := by
    filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < r₁ / 4 by linarith)] with y hy
    have hy1 : y ∈ Metric.ball x r₁ := Metric.ball_subset_ball (by linarith) hy
    have hyt : y ∈ c.val.target := (hball₁ hy1).1.2
    have hov : y ∈ overlap c c := ⟨hyt, c.val.map_target hyt⟩
    have hcc_germ : changeCoord c c =ᶠ[𝓝 y] id := by
      filter_upwards [c.val.open_target.eventually_mem hyt] with z hz
      exact c.val.right_inv hz
    have hJ_id (i r : Fin n) : J c c y i r = if i = r then 1 else 0 := by
      change fderiv ℝ (changeCoord c c) y (basisVector i) r = _
      rw [hcc_germ.fderiv_eq, fderiv_id]
      simp [basisVector, Pi.single_apply, eq_comm]
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have ht₀_y : t₀ (changeCoord c c y) = t y := by
      rw [hcc_germ.eq_of_nhds, id_eq]
      rw [show t₀ y = χ y • t y from ite_eq_left hy1, hχ1, one_smul]
    funext i l
    simp [T, hov, ht₀_y, hJ_id]
  exact ⟨T, hT_smooth, hT_germ⟩

/-- Jet-matching bridge: turns any `Curved.Generic n q U` and unpacked `Curved.Inverts n h U`
into a `CurvedMachine n (h d) (max a b)` for any chart pair `(c, d)`. -/
def chartMachine
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {U : Set (M → N)}
    (hh : SmoothTensor h) (hG : Curved.Generic n q U)
    {a b : ℕ} {Ω : Chart n M → Chart q N → Set (Inputs n q a)}
    {r : Chart n M → Chart q N → Rule n q a b}
    (hreg : ∀ c d, IsOpen (Ω c d) ∧ ContDiffOn ℝ ∞ (r c d) (Ω c d))
    (hinv : ∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
      ∃ V : Chart q N → M → R q, Curved.Along f V n ∧
        ∀ c d, ∀ x ∈ Curved.domain f c d,
          Curved.change (h d) (Curved.inCharts f c d) (V d ∘ c.val.symm) x = g c x ∧
          V d (c.val.symm x) = r c d (x, jet a (Curved.inCharts f c d) x) (jet b (g c) x))
    (c : Chart n M) (d : Chart q N) :
    CurvedMachine n (h d) (max a b) := by
  let k := max a b
  let trimA : Tower n k (R q) →L[ℝ] Tower n a (R q) := truncateTower (le_max_left a b)
  let trimB : Tower n k (Mat n) →L[ℝ] Tower n b (Mat n) := truncateTower (le_max_right a b)
  let dom : Set (Inputs n q k) :=
    {z | z.1 ∈ c.val.target ∧ value n k (R q) z.2 ∈ d.val.target ∧ (z.1, trimA z.2) ∈ Ω c d}
  let cf : Inputs n q k → Coef n q k :=
    fun z => (r c d (z.1, trimA z.2)).comp trimB
  have hdom_open : IsOpen dom :=
    (c.val.open_target.preimage continuous_fst).inter
      ((d.val.open_target.preimage ((value n k (R q)).continuous.comp continuous_snd)).inter
        ((hreg c d).1.preimage (continuous_fst.prodMk (trimA.continuous.comp continuous_snd))))
  have hcf_smooth : ContDiffOn ℝ ∞ cf dom := by
    have hmap : ContDiff ℝ ∞ (fun z : Inputs n q k => (z.1, trimA z.2)) :=
      contDiff_fst.prodMk (trimA.contDiff.comp contDiff_snd)
    have hr_comp : ContDiffOn ℝ ∞ (fun z : Inputs n q k => r c d (z.1, trimA z.2)) dom :=
      (hreg c d).2.comp hmap.contDiffOn fun _ hz => hz.2.2
    exact hr_comp.clm_comp contDiffOn_const
  refine ⟨d.val.target, d.val.open_target, hh.1 d, hh.2.1 d, dom, hdom_open,
    fun _ hz => hz.2.1, cf, hcf_smooth, ?_⟩
  intro X t x hX hd ht hs
  have hxc : x ∈ c.val.target := hd.1
  have hXd : X x ∈ d.val.target := by
    have h := hd.2.1
    rwa [value_jet] at h
  obtain ⟨g₀, hg₀, hX_g0, hX_germ⟩ := bumpExtendMap c d hX hxc hXd
  obtain ⟨T, hT, ht_germ⟩ := bumpExtendTensor c ht hs hxc
  -- Build a sequence `g_m ∈ U` approximating `g₀` at `c⁻¹ x` to order `k + 1`
  have hseq : ∀ m : ℕ, ∃ g ∈ U, g (c.val.symm x) ∈ d.val.source ∧
      ‖jet (k + 1) (Curved.inCharts g₀ c d) x - jet (k + 1) (Curved.inCharts g c d) x‖ <
        1 / ((m : ℝ) + 1) := by
    intro m
    let K_seq : ℕ → Set M := fun i => if i = 0 then {c.val.symm x} else ∅
    have hlf : LocallyFinite K_seq := by
      intro p
      refine ⟨Set.univ, Filter.univ_mem, ((Set.finite_singleton (0 : ℕ)).subset ?_)⟩
      rintro i ⟨y, hy, _⟩
      by_contra hne
      simp [K_seq] at hy
      exact hne hy.1
    let w : Curved.Window n q g₀ :=
      { order := k + 1
        src := fun _ => c
        dst := fun _ => d
        K := K_seq
        compact := fun i => by by_cases hi : i = 0 <;> simp [K_seq, hi]
        localFinite := hlf
        source := fun i => by
          by_cases hi : i = 0
          · simp [K_seq, hi, c.val.map_target hxc]
          · simp [K_seq, hi]
        target := fun i => by
          by_cases hi : i = 0
          · simp [K_seq, hi, MapsTo, hX_g0]
          · simp [K_seq, hi, MapsTo]
        eps := fun _ => 1 / ((m : ℝ) + 1)
        pos := fun _ => by positivity }
    obtain ⟨g, hgU, hclose⟩ := hG.2.2 g₀ hg₀ w
    have h0 := hclose 0 (c.val.symm x) (by change c.val.symm x ∈ K_seq 0; simp [K_seq])
    rw [c.val.right_inv hxc] at h0
    exact ⟨g, hgU, h0.1, h0.2⟩
  choose g hgU hg_src hg_dist using hseq
  -- Continuous evaluation of `Curved.change (h d) Z (fun y => cf (y, jet k Z y) (jet k (T c) y)) x`
  -- as a function of `z = jet (k + 1) Z x`
  let trimK : Tower n (k + 1) (R q) →L[ℝ] Tower n k (R q) := truncateTower (Nat.le_succ k)
  let djet_of : Tower n (k + 1) (R q) →L[ℝ] (R n →L[ℝ] Tower n k (R q)) := (rate n k (R q)).flip
  let evalChange (z : Tower n (k + 1) (R q)) : Mat n :=
    let zk := trimK z
    let Zx := value n (k + 1) (R q) z
    let dZx : Fin n → R q := fun i => probe (k + 1) [i] z
    let Wx := cf (x, zk) (jet k (T c) x)
    let dWx : R n → R q := fun v =>
      fderiv ℝ cf (x, zk) (v, djet_of z v) (jet k (T c) x) +
        cf (x, zk) (fderiv ℝ (jet k (T c)) x v)
    fun i l =>
      Curved.contract (fderiv ℝ (h d) Zx Wx) (dZx i) (dZx l) +
        Curved.contract (h d Zx) (dWx (basisVector i)) (dZx l) +
        Curved.contract (h d Zx) (dZx i) (dWx (basisVector l))
  have heval_eq {Z : R n → R q} (hZ : Reg Z x) (hZdom : (x, jet k Z x) ∈ dom) :
      evalChange (jet (k + 1) Z x) =
        Curved.change (h d) Z (fun y => cf (y, jet k Z y) (jet k (T c) y)) x := by
    have htrim : trimK (jet (k + 1) Z x) = jet k Z x := by
      funext i; rfl
    have hval : value n (k + 1) (R q) (jet (k + 1) Z x) = Z x := value_jet Z x (k + 1)
    have hprobe (i : Fin n) : probe (k + 1) [i] (jet (k + 1) Z x) = fderiv ℝ Z x (basisVector i) := by
      simp only [probe, List.length_singleton, Nat.le_add_left, ↓reduceDIte,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousMultilinearMap.apply_apply, jet]
      rw [iteratedFDeriv_one_apply]
      rfl
    have hdjet (v : R n) : djet_of (jet (k + 1) Z x) v = fderiv ℝ (jet k Z) x v := by
      change rate n k (R q) v (jet (k + 1) Z x) = fderiv ℝ (jet k Z) x v
      exact (rate_jet hZ.atPt k v).symm
    have hTreg : Reg (T c) x :=
      (c.val.open_target.eventually_mem hxc).mono fun y hy =>
        (hT.1 c).contDiffAt (c.val.open_target.mem_nhds hy)
    have hcf_diff : DifferentiableAt ℝ cf (x, jet k Z x) :=
      (hcf_smooth.contDiffAt (hdom_open.mem_nhds hZdom)).differentiableAt (by simp)
    have hpair_diff : DifferentiableAt ℝ (fun y => (y, jet k Z y)) x :=
      differentiableAt_id.prodMk ((jet_smooth hZ.atPt k).differentiableAt (by simp))
    have h1_diff : DifferentiableAt ℝ (fun y => cf (y, jet k Z y)) x :=
      hcf_diff.comp (f := fun y => (y, jet k Z y)) x hpair_diff
    have h2_diff : DifferentiableAt ℝ (jet k (T c)) x :=
      (jet_smooth hTreg.atPt k).differentiableAt (by simp)
    have hfd_W (v : R n) :
        fderiv ℝ (fun y => cf (y, jet k Z y) (jet k (T c) y)) x v =
          fderiv ℝ cf (x, jet k Z x) (v, fderiv ℝ (jet k Z) x v) (jet k (T c) x) +
            cf (x, jet k Z x) (fderiv ℝ (jet k (T c)) x v) := by
      have hclm := (h1_diff.hasFDerivAt.clm_apply h2_diff.hasFDerivAt).fderiv
      rw [hclm]
      change cf (x, jet k Z x) (fderiv ℝ (jet k (T c)) x v) +
          fderiv ℝ (fun y => cf (y, jet k Z y)) x v (jet k (T c) x) = _
      rw [add_comm]
      congr 1
      have hcomp' := (hcf_diff.hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk ((jet_smooth hZ.atPt k).differentiableAt (by simp)).hasFDerivAt)).fderiv
      change ((fderiv ℝ (cf ∘ fun y => (id y, jet k Z y)) x) v) (jet k (T c) x) = _
      rw [hcomp']
      rfl
    funext i l
    simp only [evalChange, Curved.change, htrim, hval, hprobe, hdjet, hfd_W]
  have heval_cont : ContinuousAt evalChange (jet (k + 1) X x) := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun l => ?_
    have htrim_c : ContinuousAt (fun z => (x, trimK z)) (jet (k + 1) X x) :=
      continuousAt_const.prodMk trimK.continuous.continuousAt
    have hcf_at : ContDiffAt ℝ ∞ cf (x, trimK (jet (k + 1) X x)) := by
      have htrim : trimK (jet (k + 1) X x) = jet k X x := by funext j; rfl
      rw [htrim]
      exact hcf_smooth.contDiffAt (hdom_open.mem_nhds hd)
    have hhd_at : ContDiffAt ℝ ∞ (h d) (value n (k + 1) (R q) (jet (k + 1) X x)) := by
      rw [value_jet]
      exact (hh.1 d).contDiffAt (d.val.open_target.mem_nhds hXd)
    have hval_c : ContinuousAt (value n (k + 1) (R q)) (jet (k + 1) X x) :=
      (value n (k + 1) (R q)).continuous.continuousAt
    have hcf_c : ContinuousAt (fun z => cf (x, trimK z)) (jet (k + 1) X x) :=
      hcf_at.continuousAt.comp (f := fun z => (x, trimK z)) htrim_c
    have hfd_cf_c : ContinuousAt (fun z => fderiv ℝ cf (x, trimK z)) (jet (k + 1) X x) :=
      (hcf_at.fderiv_right (m := ∞) (by simp)).continuousAt.comp (f := fun z => (x, trimK z)) htrim_c
    have hhd_c : ContinuousAt (fun z => h d (value n (k + 1) (R q) z)) (jet (k + 1) X x) :=
      hhd_at.continuousAt.comp hval_c
    have hfd_hd_c : ContinuousAt (fun z => fderiv ℝ (h d) (value n (k + 1) (R q) z)) (jet (k + 1) X x) :=
      (hhd_at.fderiv_right (m := ∞) (by simp)).continuousAt.comp hval_c
    have hWx_c : ContinuousAt (fun z => cf (x, trimK z) (jet k (T c) x)) (jet (k + 1) X x) :=
      hcf_c.clm_apply continuousAt_const
    have hdWx_c (v : R n) : ContinuousAt
        (fun z => fderiv ℝ cf (x, trimK z) (v, djet_of z v) (jet k (T c) x) +
          cf (x, trimK z) (fderiv ℝ (jet k (T c)) x v)) (jet (k + 1) X x) := by
      have harg : ContinuousAt (fun z => (v, djet_of z v)) (jet (k + 1) X x) :=
        continuousAt_const.prodMk (djet_of.continuous.continuousAt.clm_apply continuousAt_const)
      exact ((hfd_cf_c.clm_apply harg).clm_apply continuousAt_const).add
        (hcf_c.clm_apply continuousAt_const)
    have hsum_c {ι : Type} [DecidableEq ι] (s : Finset ι) {F : ι → Tower n (k + 1) (R q) → ℝ}
        (hF : ∀ t ∈ s, ContinuousAt (F t) (jet (k + 1) X x)) :
        ContinuousAt (fun z => ∑ t ∈ s, F t z) (jet (k + 1) X x) := by
      induction s using Finset.induction with
      | empty => simpa using continuousAt_const
      | insert t s ht ih =>
        simp_rw [Finset.sum_insert ht]
        exact (hF t (Finset.mem_insert_self _ _)).add
          (ih fun u hu => hF u (Finset.mem_insert_of_mem hu))
    have hcontract_c {M_f : Tower n (k + 1) (R q) → Mat q} {u_f v_f : Tower n (k + 1) (R q) → R q}
        (hMf : ContinuousAt M_f (jet (k + 1) X x))
        (huf : ContinuousAt u_f (jet (k + 1) X x))
        (hvf : ContinuousAt v_f (jet (k + 1) X x)) :
        ContinuousAt (fun z => Curved.contract (M_f z) (u_f z) (v_f z)) (jet (k + 1) X x) := by
      refine hsum_c Finset.univ fun a1 _ => hsum_c Finset.univ fun b1 _ => ?_
      have hMab : ContinuousAt (fun z => M_f z a1 b1) (jet (k + 1) X x) :=
        ((continuous_apply b1).continuousAt.comp ((continuous_apply a1).continuousAt.comp hMf))
      have hua : ContinuousAt (fun z => u_f z a1) (jet (k + 1) X x) :=
        (continuous_apply a1).continuousAt.comp huf
      have hvb : ContinuousAt (fun z => v_f z b1) (jet (k + 1) X x) :=
        (continuous_apply b1).continuousAt.comp hvf
      exact (hMab.mul hua).mul hvb
    exact ((hcontract_c (hfd_hd_c.clm_apply hWx_c)
        (probe (k + 1) [i]).continuous.continuousAt (probe (k + 1) [l]).continuous.continuousAt).add
      (hcontract_c hhd_c (hdWx_c (basisVector i)) (probe (k + 1) [l]).continuous.continuousAt)).add
      (hcontract_c hhd_c (probe (k + 1) [i]).continuous.continuousAt (hdWx_c (basisVector l)))
  -- Show `jet (k + 1) (inCharts (g m) c d) x → jet (k + 1) X x`
  have hjet_tend : Tendsto (fun m => jet (k + 1) (Curved.inCharts (g m) c d) x) atTop
      (𝓝 (jet (k + 1) X x)) := by
    have hg0_eq : jet (k + 1) (Curved.inCharts g₀ c d) x = jet (k + 1) X x :=
      Curved.Atlas.jet_eq hX_germ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev, ← hg0_eq]
    exact (hg_dist m).le
  -- Eventually `(x, jet k (inCharts (g m) c d) x) ∈ dom`, and at all such `m`,
  -- `evalChange (jet (k + 1) (inCharts (g m) c d) x) = T c x`
  have htrim_tend : Tendsto (fun m => (x, jet k (Curved.inCharts (g m) c d) x)) atTop
      (𝓝 (x, jet k X x)) := by
    have heq (Z : R n → R q) : jet k Z x = trimK (jet (k + 1) Z x) := by funext j; rfl
    simp_rw [heq]
    exact (tendsto_const_nhds (x := x)).prodMk_nhds (trimK.continuous.continuousAt.tendsto.comp hjet_tend)
  have hev_const : (fun m => evalChange (jet (k + 1) (Curved.inCharts (g m) c d) x)) =ᶠ[atTop]
      fun _ => T c x := by
    filter_upwards [htrim_tend (hdom_open.mem_nhds hd)] with m hm_dom
    have hdom_gm : x ∈ Curved.domain (g m) c d := ⟨hxc, hg_src m⟩
    have hgm_sm : Curved.Smooth n q (g m) := hG.1 (g m) (hgU m)
    rw [heval_eq (Curved.Atlas.reg hgm_sm hdom_gm) hm_dom]
    obtain ⟨V, _, hV⟩ := hinv (g m) (hgU m) T hT
    have hV_germ : V d ∘ c.val.symm =ᶠ[𝓝 x]
        fun y => cf (y, jet k (Curved.inCharts (g m) c d) y) (jet k (T c) y) := by
      filter_upwards [(Curved.Atlas.dom_open hgm_sm c d).eventually_mem hdom_gm] with y hy
      exact (hV c d y hy).2
    have hch_eq : Curved.change (h d) (Curved.inCharts (g m) c d)
        (fun y => cf (y, jet k (Curved.inCharts (g m) c d) y) (jet k (T c) y)) x =
        Curved.change (h d) (Curved.inCharts (g m) c d) (V d ∘ c.val.symm) x := by
      have hval' := hV_germ.symm.eq_of_nhds
      funext i l
      simp only [Curved.change, hval', hV_germ.symm.fderiv_eq]
    rw [hch_eq]
    exact (hV c d x hdom_gm).1
  have hlim_eq : evalChange (jet (k + 1) X x) = T c x :=
    tendsto_nhds_unique (heval_cont.tendsto.comp hjet_tend)
      (tendsto_const_nhds.congr' hev_const.symm)
  have hfinal_eq : Curved.change (h d) X (fun y => cf (y, jet k X y) (jet k t y)) x =
      Curved.change (h d) X (fun y => cf (y, jet k X y) (jet k (T c) y)) x := by
    have hW_germ : (fun y => cf (y, jet k X y) (jet k t y)) =ᶠ[𝓝 x]
        fun y => cf (y, jet k X y) (jet k (T c) y) := by
      filter_upwards [eventually_eventually_nhds.mpr ht_germ] with y hy
      rw [Curved.Atlas.jet_eq (EventuallyEq.symm hy)]
    have hval' := hW_germ.eq_of_nhds
    funext i l
    simp only [Curved.change, hval', hW_germ.fderiv_eq]
  rw [hfinal_eq, ← heval_eq hX hd, hlim_eq]
  exact ht_germ.eq_of_nhds

/-! ### 3. Curved chart placement, transfer across chart pairs, and `(n + 2)`-color rounds -/

open Classical in
/-- Place a chart-local target displacement `v : R n → R q` into chart pair `(c, d)` around `Y`. -/
def curvedPlace (c : Chart n M) (d : Chart q N) (Y : M → N) (v : R n → R q) (p : M) : N :=
  if p ∈ c.val.source ∧ Y p ∈ d.val.source then
    d.val.symm (d.val (Y p) + v (c.val p))
  else Y p

lemma curvedPlace_off {D : Cover n M} {i : ℕ} {d : Chart q N} {Y : M → N} {v : R n → R q}
    (hv : Off (outer D i) v) {p : M} (hp : p ∉ D.L i) :
    curvedPlace (D.chart i) d Y v p = Y p := by
  unfold curvedPlace
  split
  · rename_i h
    have hv0 : v ((D.chart i).val p) = 0 := by
      apply hv
      rintro ⟨z, hz, he⟩
      exact hp (((D.chart i).val.injOn (D.inside i hz) h.1 he) ▸ hz)
    rw [hv0, add_zero, d.val.left_inv h.2]
  · rfl

lemma curvedPlace_inCharts_germ {c : Chart n M} {d : Chart q N} {Y : M → N} {v : R n → R q}
    (hY : Curved.Smooth n q Y) (hv : ContDiff ℝ ∞ v)
    {x : R n} (hx : x ∈ Curved.domain Y c d)
    (hsum : Curved.inCharts Y c d x + v x ∈ d.val.target) :
    Curved.inCharts (curvedPlace c d Y v) c d =ᶠ[𝓝 x] Curved.inCharts Y c d + v := by
  have hcont : ContinuousAt (fun y => Curved.inCharts Y c d y + v y) x :=
    (Curved.Atlas.reg hY hx).atPt.continuousAt.add hv.continuous.continuousAt
  filter_upwards [(Curved.Atlas.dom_open hY c d).eventually_mem hx,
    hcont (d.val.open_target.mem_nhds hsum)] with y hy hyt
  change d.val (curvedPlace c d Y v (c.val.symm y)) = Curved.inCharts Y c d y + v y
  have hcond : c.val.symm y ∈ c.val.source ∧ Y (c.val.symm y) ∈ d.val.source :=
    ⟨c.val.map_target hy.1, hy.2⟩
  rw [curvedPlace, ite_eq_left hcond, c.val.right_inv hy.1]
  exact d.val.right_inv hyt

lemma curvedPlace_smooth
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {D : Cover n M} {i : ℕ} {d : Chart q N} {Y : M → N} {v : R n → R q}
    (hY : Curved.Smooth n q Y) (hv : ContDiff ℝ ∞ v) (hoff : Off (outer D i) v)
    (hmap : MapsTo Y (D.L i) d.val.source)
    (htarg : ∀ x ∈ outer D i, Curved.inCharts Y (D.chart i) d x + v x ∈ d.val.target) :
    Curved.Smooth n q (curvedPlace (D.chart i) d Y v) := by
  let c := D.chart i
  have hY_cont : Continuous (curvedPlace c d Y v) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ D.L i
    · have hpc : p ∈ c.val.source := D.inside i hp
      have hpd : Y p ∈ d.val.source := hmap hp
      have hopen : IsOpen (c.val.source ∩ Y ⁻¹' d.val.source) :=
        c.val.open_source.inter (hY.1.isOpen_preimage _ d.val.open_source)
      have hev : curvedPlace c d Y v =ᶠ[𝓝 p] fun q => d.val.symm (d.val (Y q) + v (c.val q)) := by
        filter_upwards [hopen.eventually_mem ⟨hpc, hpd⟩] with q hq
        exact ite_eq_left hq
      have hpt : d.val (Y p) + v (c.val p) ∈ d.val.target := by
        have h1 := htarg (c.val p) ⟨p, hp, rfl⟩
        simpa [c, Curved.inCharts, (D.chart i).val.left_inv hpc] using h1
      have hcont : ContinuousAt (fun q => d.val.symm (d.val (Y q) + v (c.val q))) p :=
        (d.val.symm.continuousAt hpt).comp (f := fun q => d.val (Y q) + v (c.val q))
          (((d.val.continuousAt hpd).comp hY.1.continuousAt).add
            (hv.continuous.continuousAt.comp (c.val.continuousAt hpc)))
      exact hcont.congr hev.symm
    · have hev : curvedPlace c d Y v =ᶠ[𝓝 p] Y := by
        filter_upwards [(D.large i).isClosed.isOpen_compl.eventually_mem hp] with q hq
        exact curvedPlace_off hoff hq
      exact hY.1.continuousAt.congr hev.symm
  refine ⟨hY_cont, fun a e u hu => ?_⟩
  by_cases hp : a.val.symm u ∈ D.L i
  · have hpc : a.val.symm u ∈ c.val.source := D.inside i hp
    have hpd : Y (a.val.symm u) ∈ d.val.source := hmap hp
    have hov : u ∈ overlap a c := ⟨hu.1, hpc⟩
    have hdom_c : changeCoord a c u ∈ Curved.domain Y c d :=
      Curved.Atlas.at_dom hpc hpd
    have hsum_t : Curved.inCharts Y c d (changeCoord a c u) + v (changeCoord a c u) ∈ d.val.target :=
      htarg _ ⟨a.val.symm u, hp, rfl⟩
    have hde_ov : Curved.inCharts Y c d (changeCoord a c u) + v (changeCoord a c u) ∈ overlap d e := by
      refine ⟨hsum_t, ?_⟩
      have hpl : curvedPlace c d Y v (a.val.symm u) =
          d.val.symm (Curved.inCharts Y c d (changeCoord a c u) + v (changeCoord a c u)) := by
        rw [curvedPlace, ite_eq_left ⟨hpc, hpd⟩]
        simp [Curved.inCharts, changeCoord, c.val.left_inv hpc]
      change d.val.symm (Curved.inCharts Y c d (changeCoord a c u) + v (changeCoord a c u)) ∈ e.val.source
      rw [← hpl]
      exact hu.2
    have hev : Curved.inCharts (curvedPlace c d Y v) a e =ᶠ[𝓝 u]
        fun y => changeCoord d e ((Curved.inCharts Y c d + v) (changeCoord a c y)) := by
      have hopen : IsOpen (c.val.source ∩ Y ⁻¹' d.val.source) :=
        c.val.open_source.inter (hY.1.isOpen_preimage _ d.val.open_source)
      have htend : Tendsto a.val.symm (𝓝 u) (𝓝 (a.val.symm u)) :=
        (a.val.symm.continuousAt hu.1).tendsto
      filter_upwards [(overlap_open a c).eventually_mem hov,
        htend.eventually (hopen.eventually_mem ⟨hpc, hpd⟩)] with y hy hy'
      change e.val (curvedPlace c d Y v (a.val.symm y)) =
        e.val (d.val.symm (d.val (Y (c.val.symm (c.val (a.val.symm y)))) + v (c.val (a.val.symm y))))
      rw [curvedPlace, ite_eq_left ⟨hy'.1, hy'.2⟩, c.val.left_inv hy.2]
    have hcd : ContDiffAt ℝ ∞
        (fun y => changeCoord d e ((Curved.inCharts Y c d + v) (changeCoord a c y))) u :=
      (change_smooth hde_ov).comp (f := fun y => (Curved.inCharts Y c d + v) (changeCoord a c y)) u
        (((Curved.Atlas.reg hY hdom_c).atPt.add hv.contDiffAt).comp u (change_smooth hov))
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : Curved.inCharts (curvedPlace c d Y v) a e =ᶠ[𝓝 u] Curved.inCharts Y a e := by
      have htend : Tendsto a.val.symm (𝓝 u) (𝓝 (a.val.symm u)) :=
        (a.val.symm.continuousAt hu.1).tendsto
      filter_upwards [htend.eventually ((D.large i).isClosed.isOpen_compl.eventually_mem hp)] with y hy
      exact congrArg e.val (curvedPlace_off hoff hy)
    have hdom_Y : u ∈ Curved.domain Y a e := by
      refine ⟨hu.1, ?_⟩
      have heq : curvedPlace c d Y v (a.val.symm u) = Y (a.val.symm u) := curvedPlace_off hoff hp
      change Y (a.val.symm u) ∈ e.val.source
      rw [← heq]
      exact hu.2
    exact ((Curved.Atlas.reg hY hdom_Y).atPt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Control of `Y` relative to a reference map `f` in all patches of a cover `D` with target charts `dst`. -/
def CurvedBox (D : Cover n M) (dst : ℕ → Chart q N) (a : ℕ) (r : Gauge) (f Y : M → N) : Prop :=
  ∀ i, MapsTo Y (D.L i) (dst i).val.source ∧
    ∀ p ∈ D.L i,
      Control a (Curved.inCharts Y (D.chart i) (dst i) - Curved.inCharts f (D.chart i) (dst i))
        ((D.chart i).val p) (r i).val

lemma CurvedBox.mono {D : Cover n M} {dst : ℕ → Chart q N} {a b : ℕ} {r s : Gauge} {f Y : M → N}
    (h : CurvedBox D dst a r f Y) (hb : b ≤ a) (hs : ∀ i, (r i).val ≤ (s i).val) :
    CurvedBox D dst b s f Y :=
  fun i => ⟨(h i).1, fun p hp => ((h i).2 p hp).mono hb (hs i)⟩

lemma CurvedBox.left {D : Cover n M} {dst : ℕ → Chart q N} {a b : ℕ} {r s : Gauge} {f Y : M → N}
    (h : CurvedBox D dst (max a b) (meet r s) f Y) : CurvedBox D dst a r f Y :=
  h.mono (le_max_left _ _) (fun _ => min_le_left _ _)

lemma CurvedBox.right {D : Cover n M} {dst : ℕ → Chart q N} {a b : ℕ} {r s : Gauge} {f Y : M → N}
    (h : CurvedBox D dst (max a b) (meet r s) f Y) : CurvedBox D dst b s f Y :=
  h.mono (le_max_right _ _) (fun _ => min_le_right _ _)

/-- Curved chart-pair transfer on a compact set `K ⊆ c.source ∩ a.source`, using `Atlas.rebase_smooth`. -/
lemma curved_across
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {f : M → N} (hf : Curved.Smooth n q f)
    {c a : Chart n M} {d e : Chart q N} {K : Set M}
    (hK : IsCompact K) (hc : K ⊆ c.val.source) (ha : K ⊆ a.val.source)
    (hd : MapsTo f K d.val.source) (he : MapsTo f K e.val.source)
    (ord : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : M → N, Curved.Smooth n q Y →
      MapsTo Y K d.val.source →
      (∀ p ∈ K, Control ord (Curved.inCharts Y c d - Curved.inCharts f c d) (c.val p) δ) →
      MapsTo Y K e.val.source ∧
      ∀ p ∈ K, ‖Curved.Atlas.atPoint ord Y a e p - Curved.Atlas.atPoint ord f a e p‖ < ε := by
  let : ProperSpace (Inputs n q ord) := FiniteDimensional.proper ℝ _
  let inp : M → Inputs n q ord := fun p => Curved.Atlas.input ord f c d (c.val p)
  have hinp_cont : ContinuousOn inp K := by
    intro p hp
    have hdom := Curved.Atlas.at_dom (hc hp) (hd hp)
    have h1 : ContinuousAt c.val p := c.val.continuousAt (hc hp)
    have h2 : ContinuousAt (fun q => jet ord (Curved.inCharts f c d) (c.val q)) p :=
      (jet_smooth (Curved.Atlas.reg hf hdom).atPt ord).continuousAt.comp h1
    exact (h1.prodMk h2).continuousWithinAt
  have hK_inp : IsCompact (inp '' K) := hK.image_of_continuousOn hinp_cont
  -- Open set `O` of inputs where `z.1 ∈ overlap c a` and `pos z ∈ overlap d e`
  let O : Set (Inputs n q ord) :=
    {z | z.1 ∈ overlap c a ∧ Curved.Atlas.pos z ∈ overlap d e}
  have hO_open : IsOpen O :=
    ((overlap_open c a).preimage continuous_fst).inter
      ((overlap_open d e).preimage ((value n ord (R q)).continuous.comp continuous_snd))
  have hK_sub_O : inp '' K ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨c.val.map_source (hc hp), by
      change c.val.symm (c.val p) ∈ a.val.source
      rw [c.val.left_inv (hc hp)]
      exact ha hp⟩, ?_⟩
    rw [Curved.Atlas.pos_input]
    exact Curved.Atlas.to_target (Curved.Atlas.at_dom (hc hp) (hd hp))
      (by rw [c.val.left_inv (hc hp)]; exact he hp)
  obtain ⟨η₁, hη₁, hth₁⟩ := hK_inp.exists_cthickening_subset_open hO_open hK_sub_O
  have hreb_cont : ContinuousOn (Curved.Atlas.rebase c a d e) (Metric.cthickening η₁ (inp '' K)) :=
    fun z hz => (Curved.Atlas.rebase_smooth (hth₁ hz).1 (hth₁ hz).2).continuousAt.continuousWithinAt
  have huc := hK_inp.cthickening.uniformContinuousOn_of_continuous hreb_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₂, hη₂, hη₂_spec⟩ := huc ε hε
  refine ⟨min η₁ (η₂ / 2), lt_min hη₁ (half_pos hη₂), fun Y hY hYd hctrl => ?_⟩
  have hmem (p : M) (hp : p ∈ K) :
      Curved.Atlas.input ord Y c d (c.val p) ∈ Metric.cthickening η₁ (inp '' K) := by
    apply Metric.closedBall_subset_cthickening (mem_image_of_mem inp hp) η₁
    rw [Metric.mem_closedBall]
    change dist (c.val p, jet ord (Curved.inCharts Y c d) (c.val p))
      (c.val p, jet ord (Curved.inCharts f c d) (c.val p)) ≤ η₁
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm_sub]
    have hdomY := Curved.Atlas.at_dom (hc hp) (hYd hp)
    have hdomf := Curved.Atlas.at_dom (hc hp) (hd hp)
    rw [← jet_sub (Curved.Atlas.reg hY hdomY).atPt (Curved.Atlas.reg hf hdomf).atPt]
    exact (control_iff.mp (hctrl p hp)).trans (min_le_left _ _)
  have hYe : MapsTo Y K e.val.source := by
    intro p hp
    have hov := (hth₁ (hmem p hp)).2
    rw [Curved.Atlas.pos_input] at hov
    have h1 : d.val.symm (d.val (Y (c.val.symm (c.val p)))) ∈ e.val.source := hov.2
    rwa [c.val.left_inv (hc hp), d.val.left_inv (hYd hp)] at h1
  refine ⟨hYe, fun p hp => ?_⟩
  have hdomY := Curved.Atlas.at_dom (hc hp) (hYd hp)
  have hdomf := Curved.Atlas.at_dom (hc hp) (hd hp)
  have hov_p : c.val p ∈ overlap c a :=
    ⟨c.val.map_source (hc hp), by rw [mem_preimage, c.val.left_inv (hc hp)]; exact ha hp⟩
  have h1 := Curved.Atlas.rebase_eq (k := ord) hY hdomY hov_p
    (by rw [c.val.left_inv (hc hp)]; exact hYe hp)
  have h2 := Curved.Atlas.rebase_eq (k := ord) hf hdomf hov_p
    (by rw [c.val.left_inv (hc hp)]; exact he hp)
  rw [c.val.left_inv (hc hp)] at h1 h2
  rw [← h1, ← h2, ← dist_eq_norm_sub]
  refine hη₂_spec _ (hmem p hp) _ (Metric.self_subset_cthickening _ (mem_image_of_mem inp hp)) ?_
  change dist (c.val p, jet ord (Curved.inCharts Y c d) (c.val p))
    (c.val p, jet ord (Curved.inCharts f c d) (c.val p)) < η₂
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm_sub,
    ← jet_sub (Curved.Atlas.reg hY hdomY).atPt (Curved.Atlas.reg hf hdomf).atPt]
  exact ((control_iff.mp (hctrl p hp)).trans (min_le_right _ _)).trans_lt (half_lt_self hη₂)

/-- Transfer a `CurvedBox` to a `Curved.Window n q f`. -/
lemma curved_to_window
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {D : Cover n M} {dst : ℕ → Chart q N} {f : M → N}
    (hf : Curved.Smooth n q f) (hmap : ∀ i, MapsTo f (D.L i) (dst i).val.source)
    (w : Curved.Window n q f) :
    ∃ r : Gauge, ∀ Y : M → N, Curved.Smooth n q Y →
      CurvedBox D dst w.order r f Y → Curved.Close w Y := by
  suffices hh : ∀ i, ∃ t : Pos, ∀ j, ∀ p ∈ D.L i, p ∈ w.K j →
      ∀ Y : M → N, Curved.Smooth n q Y → MapsTo Y (D.L i) (dst i).val.source →
      (∀ z ∈ D.L i, Control w.order
        (Curved.inCharts Y (D.chart i) (dst i) - Curved.inCharts f (D.chart i) (dst i))
        ((D.chart i).val z) t.val) →
      Y p ∈ (w.dst j).val.source ∧
        ‖Curved.Atlas.atPoint w.order f (w.src j) (w.dst j) p -
          Curved.Atlas.atPoint w.order Y (w.src j) (w.dst j) p‖ < w.eps j by
    obtain ⟨r, hr⟩ := Classical.skolem.mp hh
    refine ⟨r, fun Y hY hbox j p hp => ?_⟩
    obtain ⟨i, hi⟩ := D.covers p
    have hi' : p ∈ D.L i := interior_subset (D.nested i (interior_subset hi))
    exact hr i j p hi' hp Y hY (hbox i).1 (hbox i).2
  intro i
  have hfin : {j | (w.K j ∩ D.L i).Nonempty}.Finite :=
    w.localFinite.finite_nonempty_inter_compact (D.large i)
  have hδ (j : ℕ) (_ : (w.K j ∩ D.L i).Nonempty) :=
    curved_across hf ((w.compact j).inter (D.large i))
      (inter_subset_right.trans (D.inside i)) (inter_subset_left.trans (w.source j))
      ((hmap i).mono_left inter_subset_right) ((w.target j).mono_left inter_subset_left)
      w.order (w.pos j)
  choose δ hδ_pos hδ_spec using hδ
  -- Take minimum of `δ j` over the finite set `S = {j | (w.K j ∩ D.L i).Nonempty}`
  let S : Finset ℕ := hfin.toFinset
  let t_val : ℝ := if hS : S.Nonempty then
      S.inf' hS (fun j => if hj : j ∈ S then δ j (hfin.mem_toFinset.mp hj) else 1)
    else 1
  have ht_pos : 0 < t_val := by
    unfold t_val
    split
    · rename_i hS
      rw [Finset.lt_inf'_iff]
      intro j hj
      simp only [hj, ↓reduceDIte]
      exact hδ_pos j (hfin.mem_toFinset.mp hj)
    · exact zero_lt_one
  refine ⟨⟨t_val, ht_pos⟩, fun j p hp hj Y hY hYd hctrl => ?_⟩
  have hmemS : j ∈ S := hfin.mem_toFinset.mpr ⟨p, hj, hp⟩
  have ht_le : t_val ≤ δ j ⟨p, hj, hp⟩ := by
    have hS : S.Nonempty := ⟨j, hmemS⟩
    simp only [t_val, hS, ↓reduceDIte]
    have hle := Finset.inf'_le (f := fun l => if hl : l ∈ S then δ l (hfin.mem_toFinset.mp hl) else 1) hmemS
    simpa only [hmemS, ↓reduceDIte] using hle
  have hres := hδ_spec j ⟨p, hj, hp⟩ Y hY (hYd.mono_left inter_subset_right)
    (fun z hz => (hctrl z hz.2).mono le_rfl ht_le)
  refine ⟨hres.1 ⟨hj, hp⟩, ?_⟩
  rw [norm_sub_rev]
  exact hres.2 p ⟨hj, hp⟩

/-- Transfer `CurvedBox` across overlapping patches of the same cover `(D, dst)`. -/
lemma curved_transfer
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {D : Cover n M} {dst : ℕ → Chart q N} {f : M → N}
    (hf : Curved.Smooth n q f) (hmap : ∀ i, MapsTo f (D.L i) (dst i).val.source)
    (ord : ℕ) (r : Gauge) :
    ∃ t : Gauge, ∀ i j, ∀ p ∈ D.L i, p ∈ D.L j →
      ∀ Y : M → N, Curved.Smooth n q Y → MapsTo Y (D.L i) (dst i).val.source →
      (∀ z ∈ D.L i, Control ord
        (Curved.inCharts Y (D.chart i) (dst i) - Curved.inCharts f (D.chart i) (dst i))
        ((D.chart i).val z) (t i).val) →
      Y p ∈ (dst j).val.source ∧
        Control ord
          (Curved.inCharts Y (D.chart j) (dst j) - Curved.inCharts f (D.chart j) (dst j))
          ((D.chart j).val p) (r j).val := by
  let w : Curved.Window n q f :=
    ⟨ord, D.chart, dst, D.L, D.large, D.localFinite, D.inside, hmap, fun j => (r j).val,
      fun j => (r j).property⟩
  suffices hh : ∀ i, ∃ t : Pos, ∀ j, ∀ p ∈ D.L i, p ∈ D.L j →
      ∀ Y : M → N, Curved.Smooth n q Y → MapsTo Y (D.L i) (dst i).val.source →
      (∀ z ∈ D.L i, Control ord
        (Curved.inCharts Y (D.chart i) (dst i) - Curved.inCharts f (D.chart i) (dst i))
        ((D.chart i).val z) t.val) →
      Y p ∈ (dst j).val.source ∧
        Control ord
          (Curved.inCharts Y (D.chart j) (dst j) - Curved.inCharts f (D.chart j) (dst j))
          ((D.chart j).val p) (r j).val from
    Classical.skolem.mp hh
  intro i
  have hfin : {j | (D.L j ∩ D.L i).Nonempty}.Finite :=
    D.localFinite.finite_nonempty_inter_compact (D.large i)
  have hδ (j : ℕ) (_ : (D.L j ∩ D.L i).Nonempty) :=
    curved_across hf ((D.large j).inter (D.large i))
      (inter_subset_right.trans (D.inside i)) (inter_subset_left.trans (D.inside j))
      ((hmap i).mono_left inter_subset_right) ((hmap j).mono_left inter_subset_left)
      ord (r j).property
  choose δ hδ_pos hδ_spec using hδ
  let S : Finset ℕ := hfin.toFinset
  let t_val : ℝ := if hS : S.Nonempty then
      S.inf' hS (fun j => if hj : j ∈ S then δ j (hfin.mem_toFinset.mp hj) else 1)
    else 1
  have ht_pos : 0 < t_val := by
    unfold t_val
    split
    · rename_i hS
      rw [Finset.lt_inf'_iff]
      intro j hj
      simp only [hj, ↓reduceDIte]
      exact hδ_pos j (hfin.mem_toFinset.mp hj)
    · exact zero_lt_one
  refine ⟨⟨t_val, ht_pos⟩, fun j p hp hj Y hY hYd hctrl => ?_⟩
  have hmemS : j ∈ S := hfin.mem_toFinset.mpr ⟨p, hj, hp⟩
  have ht_le : t_val ≤ δ j ⟨p, hj, hp⟩ := by
    have hS : S.Nonempty := ⟨j, hmemS⟩
    simp only [t_val, hS, ↓reduceDIte]
    have hle := Finset.inf'_le (f := fun l => if hl : l ∈ S then δ l (hfin.mem_toFinset.mp hl) else 1) hmemS
    simpa only [hmemS, ↓reduceDIte] using hle
  have hres := hδ_spec j ⟨p, hj, hp⟩ Y hY (hYd.mono_left inter_subset_right)
    (fun z hz => (hctrl z hz.2).mono le_rfl ht_le)
  refine ⟨hres.1 ⟨hj, hp⟩, ?_⟩
  have hdomY := Curved.Atlas.at_dom (D.inside j hj) (hres.1 ⟨hj, hp⟩)
  have hdomf := Curved.Atlas.at_dom (D.inside j hj) (hmap j hj)
  rw [control_iff, jet_sub (Curved.Atlas.reg hY hdomY).atPt (Curved.Atlas.reg hf hdomf).atPt]
  exact (hres.2 p ⟨hj, hp⟩).le

/-- Data of one curved patch displacement supported in `D.L i`. -/
structure CurvedChange (D : Cover n M) (dst : ℕ → Chart q N) (ρ : Partition n M)
    (h : Tensors q N) (Y : M → N) (g : Tensors n M) (i m : ℕ) (r : Pos) (v : R n → R q) : Prop where
  smooth : ContDiff ℝ ∞ v
  off : Off (outer D i) v
  small : Small m v r.val
  target : ∀ x ∈ outer D i, Curved.inCharts Y (D.chart i) (dst i) x + v x ∈ (dst i).val.target
  delta : ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x ∈ D.L i →
    pullback h (curvedPlace (D.chart i) (dst i) Y v) c x =
      pullback h Y c x + ρ i (c.val.symm x) • g c x

/-- Solve one patch of the curved `(n + 2)`-color iteration using `curved_localized`. -/
theorem curved_one_patch
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {D : Cover n M} {dst : ℕ → Chart q N} {ρ : Partition n M} {h : Tensors q N} {f : M → N}
    (hh : SmoothTensor h) (hρ : Inside ρ D) (hf : Curved.Smooth n q f)
    (hmap : ∀ i, MapsTo f (D.L i) (dst i).val.source)
    (S : ∀ i, CurvedMachine n (h (dst i)) k)
    (hfit : ∀ i, ∀ x ∈ outer D i, (x, jet k (Curved.inCharts f (D.chart i) (dst i)) x) ∈ (S i).domain)
    (hm : k + 1 ≤ m) (i : ℕ) (r : Pos) :
    ∃ ε : Pos, ∀ {Y : M → N} {g : Tensors n M},
      Curved.Smooth n q Y → SmoothTensor g →
      MapsTo Y (D.L i) (dst i).val.source →
      (∀ p ∈ D.L i, Control (sharpLoss k m)
        (Curved.inCharts Y (D.chart i) (dst i) - Curved.inCharts f (D.chart i) (dst i))
        ((D.chart i).val p) ε.val) →
      (∀ p ∈ D.L i, Control (sharpLoss k m) (g (D.chart i)) ((D.chart i).val p) ε.val) →
      ∃ v : R n → R q, CurvedChange D dst ρ h Y g i m r v := by
  let c := D.chart i
  let d := dst i
  -- Compact target margin inside `d.target` around `inCharts f c d '' outer D i`
  have hY_reg : ∀ x ∈ outer D i, Reg (Curved.inCharts f c d) x := by
    rintro _ ⟨p, hp, rfl⟩
    exact Curved.Atlas.reg hf (Curved.Atlas.at_dom (D.inside i hp) (hmap i hp))
  have hf_img_comp : IsCompact (Curved.inCharts f c d '' outer D i) :=
    (outer_compact D i).image_of_continuousOn fun x hx => (hY_reg x hx).atPt.continuousAt.continuousWithinAt
  have hf_img_sub : Curved.inCharts f c d '' outer D i ⊆ d.val.target := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change d.val (f (c.val.symm (c.val p))) ∈ d.val.target
    rw [c.val.left_inv (D.inside i hp)]
    exact d.val.map_source (hmap i hp)
  obtain ⟨η_t, hη_t, hth_t⟩ := hf_img_comp.exists_thickening_subset_open d.val.open_target hf_img_sub
  let r' : ℝ := min r.val (η_t / 3)
  have hr' : 0 < r' := lt_min r.property (by positivity)
  obtain ⟨b, hb, Hloc⟩ := curved_localized (S i) hm (D.compact_image i) (outer_compact D i)
    (inner_nested D i) hY_reg (hfit i) hr'
  obtain ⟨a, ha⟩ := cut_small hρ i (sharpLoss k m) hb
  refine ⟨⟨min (min b (η_t / 3)) a.val, lt_min (lt_min hb (by positivity)) a.property⟩, ?_⟩
  intro Y g hY hg hYmap h1 h2
  have he := cut_smooth hρ i hg
  have hb' := ha hg (fun p hp => (h2 p hp).mono le_rfl (min_le_right _ _))
  have hY_reg' : ∀ x ∈ outer D i, Reg (Curved.inCharts Y c d) x := by
    rintro _ ⟨p, hp, rfl⟩
    exact Curved.Atlas.reg hY (Curved.Atlas.at_dom (D.inside i hp) (hYmap hp))
  have hu : ∀ x ∈ outer D i,
      Control (sharpLoss k m) (Curved.inCharts Y c d - Curved.inCharts f c d) x b := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h1 p hp).mono le_rfl ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨v, hv, ho, hs, heq⟩ := Hloc hY_reg' hu he (cut_symm ρ i hg _) (cut_off hρ i g) hb'
  have htarg : ∀ x ∈ outer D i, Curved.inCharts Y c d x + v x ∈ d.val.target := by
    rintro x ⟨p, hp, rfl⟩
    apply hth_t
    rw [Metric.mem_thickening_iff]
    refine ⟨Curved.inCharts f c d (c.val p), mem_image_of_mem _ ⟨p, hp, rfl⟩, ?_⟩
    rw [dist_eq_norm_sub]
    have hsplit : Curved.inCharts Y c d (c.val p) + v (c.val p) - Curved.inCharts f c d (c.val p) =
        (Curved.inCharts Y c d - Curved.inCharts f c d) (c.val p) + v (c.val p) := by
      simp [Pi.sub_apply]; abel
    rw [hsplit]
    have d1 : ‖(Curved.inCharts Y c d - Curved.inCharts f c d) (c.val p)‖ ≤ η_t / 3 :=
      ((h1 p hp).val).trans ((min_le_left _ _).trans (min_le_right _ _))
    have d2 : ‖v (c.val p)‖ ≤ η_t / 3 := ((hs (c.val p)).val).trans (min_le_right _ _)
    calc
      ‖(Curved.inCharts Y c d - Curved.inCharts f c d) (c.val p) + v (c.val p)‖
        ≤ ‖(Curved.inCharts Y c d - Curved.inCharts f c d) (c.val p)‖ + ‖v (c.val p)‖ :=
          norm_add_le _ _
      _ ≤ η_t / 3 + η_t / 3 := add_le_add d1 d2
      _ < η_t := by linarith
  have hpl_sm : Curved.Smooth n q (curvedPlace c d Y v) :=
    curvedPlace_smooth hY hv ho hYmap htarg
  refine ⟨v, hv, ho, hs.mono le_rfl (min_le_left _ _), htarg, ?_⟩
  intro c' x hx hp
  have hov : x ∈ overlap c' c := ⟨hx, D.inside i hp⟩
  have hsub_eq : (pullback (n := n) h (curvedPlace c d Y v) - pullback (n := n) h Y) c' x =
      ρ i (c'.val.symm x) • g c' x := by
    apply tensor_scale ((pullback_smooth hh hpl_sm).sub (pullback_smooth hh hY)) hg hov
    let y := changeCoord c' c x
    have hy_in : y ∈ outer D i := ⟨c'.val.symm x, hp, rfl⟩
    have hdom_Y : y ∈ Curved.domain Y c d := by
      refine ⟨(switched hov).1, ?_⟩
      change Y (c.val.symm (c.val (c'.val.symm x))) ∈ d.val.source
      rw [c.val.left_inv (D.inside i hp)]
      exact hYmap hp
    have hdom_pl : y ∈ Curved.domain (curvedPlace c d Y v) c d := by
      refine ⟨(switched hov).1, ?_⟩
      change curvedPlace c d Y v (c.val.symm (c.val (c'.val.symm x))) ∈ d.val.source
      rw [c.val.left_inv (D.inside i hp), curvedPlace, ite_eq_left ⟨D.inside i hp, hYmap hp⟩]
      exact d.val.map_target (by
        have h1' := htarg y hy_in
        simpa [Curved.inCharts, y, changeCoord, c.val.left_inv (D.inside i hp)] using h1')
    have hgerm := curvedPlace_inCharts_germ hY hv hdom_Y (htarg y hy_in)
    have hind_pl : Curved.induced (h d) (Curved.inCharts (curvedPlace c d Y v) c d) y =
        Curved.induced (h d) (Curved.inCharts Y c d + v) y := by
      have hval' := hgerm.eq_of_nhds
      funext a1 b1
      simp only [Curved.induced, hval', hgerm.fderiv_eq]
    have h1 := pullback_eq_inCharts hh hpl_sm c d hdom_pl
    have h2 := pullback_eq_inCharts hh hY c d hdom_Y
    change pullback h (curvedPlace c d Y v) c y - pullback h Y c y = _
    rw [h1, h2, hind_pl, congrFun heq y, Pi.add_apply, add_sub_cancel_left,
      (cut_in ρ i g (switched hov).1).eq_of_nhds]
    simp only [weighted, changeCoord, Function.comp_apply, c.val.left_inv (D.inside i hp)]
  exact eq_add_of_sub_eq' hsub_eq

open Classical in
/-- Simultaneous curved update across all patches of color class `a`. -/
def curvedBatch (D : Cover n M) (dst : ℕ → Chart q N) (a : ℕ) (Y : M → N)
    (v₀ : ℕ → R n → R q) (p : M) : N :=
  if h : ∃ i, Active D a p i then
    curvedPlace (D.chart h.choose) (dst h.choose) Y (v₀ h.choose) p
  else Y p

lemma curvedBatch_germ [T2Space M] {C D : Cover n M} {dst : ℕ → Chart q N} {a i : ℕ}
    {Y : M → N} {v₀ : ℕ → R n → R q} {p : M}
    (H : Refinement C D) (hi : Active D a p i) (ho : ∀ l, Off (outer D l) (v₀ l)) :
    curvedBatch D dst a Y v₀ =ᶠ[𝓝 p] curvedPlace (D.chart i) (dst i) Y (v₀ i) := by
  filter_upwards [D.localFinite.iInter_compl_mem_nhds
    (fun j => (D.large j).isClosed) p] with y hy
  unfold curvedBatch
  split
  · rename_i h
    have hh := h.choose_spec
    have hp : p ∈ D.L h.choose := by
      by_contra hn
      exact mem_iInter₂.mp hy h.choose hn hh.2
    rw [unique_active H (show Active D a p h.choose from ⟨hh.1, hp⟩) hi]
  · rename_i h
    exact (curvedPlace_off (ho i) (fun he => h ⟨i, hi.1, he⟩)).symm

lemma curvedBatch_empty [T2Space M] {D : Cover n M} {dst : ℕ → Chart q N} {a : ℕ}
    {Y : M → N} {v₀ : ℕ → R n → R q} {p : M} (hn : ¬ ∃ i, Active D a p i) :
    curvedBatch D dst a Y v₀ =ᶠ[𝓝 p] Y := by
  filter_upwards [D.localFinite.iInter_compl_mem_nhds
    (fun j => (D.large j).isClosed) p] with y hy
  have he : ¬ ∃ i, Active D a y i := by
    rintro ⟨i, ha, hp⟩
    exact mem_iInter₂.mp hy i (fun h => hn ⟨i, ha, h⟩) hp
  simp [curvedBatch, he]

lemma curvedBatch_smooth
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {C D : Cover n M} {dst : ℕ → Chart q N} {ρ : Partition n M} {h : Tensors q N}
    {Y : M → N} {g : Tensors n M} {r : Gauge} {v₀ : ℕ → R n → R q}
    (H : Refinement C D) (hY : Curved.Smooth n q Y)
    (hmap : ∀ i, MapsTo Y (D.L i) (dst i).val.source)
    (hu : ∀ i, CurvedChange D dst ρ h Y g i m (r i) (v₀ i)) (a : ℕ) :
    Curved.Smooth n q (curvedBatch D dst a Y v₀) := by
  have hpl (i : ℕ) : Curved.Smooth n q (curvedPlace (D.chart i) (dst i) Y (v₀ i)) :=
    curvedPlace_smooth hY (hu i).smooth (hu i).off (hmap i) (hu i).target
  have hcont : Continuous (curvedBatch D dst a Y v₀) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hh : ∃ i, Active D a p i
    · obtain ⟨i, hi⟩ := hh
      exact (hpl i).1.continuousAt.congr (curvedBatch_germ H hi (fun l => (hu l).off)).symm
    · exact hY.1.continuousAt.congr (curvedBatch_empty hh).symm
  refine ⟨hcont, fun c e u hu_dom => ?_⟩
  have htend : Tendsto c.val.symm (𝓝 u) (𝓝 (c.val.symm u)) :=
    (c.val.symm.continuousAt hu_dom.1).tendsto
  by_cases hh : ∃ i, Active D a (c.val.symm u) i
  · obtain ⟨i, hi⟩ := hh
    have hgm := curvedBatch_germ (dst := dst) (Y := Y) H hi (fun l => (hu l).off)
    have hic : Curved.inCharts (curvedBatch D dst a Y v₀) c e =ᶠ[𝓝 u]
        Curved.inCharts (curvedPlace (D.chart i) (dst i) Y (v₀ i)) c e :=
      (hgm.comp_tendsto htend).mono fun _ hy => congrArg e.val hy
    have hdom_i : u ∈ Curved.domain (curvedPlace (D.chart i) (dst i) Y (v₀ i)) c e := by
      refine ⟨hu_dom.1, ?_⟩
      have heq : curvedBatch D dst a Y v₀ (c.val.symm u) =
          curvedPlace (D.chart i) (dst i) Y (v₀ i) (c.val.symm u) := hgm.eq_of_nhds
      change curvedPlace (D.chart i) (dst i) Y (v₀ i) (c.val.symm u) ∈ e.val.source
      rw [← heq]; exact hu_dom.2
    exact ((Curved.Atlas.reg (hpl i) hdom_i).atPt.congr_of_eventuallyEq hic).contDiffWithinAt
  · have hgm := curvedBatch_empty (D := D) (dst := dst) (Y := Y) (v₀ := v₀) hh
    have hic : Curved.inCharts (curvedBatch D dst a Y v₀) c e =ᶠ[𝓝 u] Curved.inCharts Y c e :=
      (hgm.comp_tendsto htend).mono fun _ hy => congrArg e.val hy
    have hdom_Y : u ∈ Curved.domain Y c e := by
      refine ⟨hu_dom.1, ?_⟩
      have heq : curvedBatch D dst a Y v₀ (c.val.symm u) = Y (c.val.symm u) := hgm.eq_of_nhds
      change Y (c.val.symm u) ∈ e.val.source
      rw [← heq]; exact hu_dom.2
    exact ((Curved.Atlas.reg hY hdom_Y).atPt.congr_of_eventuallyEq hic).contDiffWithinAt

lemma curvedBatch_delta
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {C D : Cover n M} {dst : ℕ → Chart q N} {ρ : Partition n M} {h : Tensors q N}
    {Y : M → N} {g : Tensors n M} {r : Gauge} {v₀ : ℕ → R n → R q}
    (H : Refinement C D) (hh : SmoothTensor h) (hρ : Inside ρ D)
    (hY : Curved.Smooth n q Y) (hmap : ∀ i, MapsTo Y (D.L i) (dst i).val.source)
    (hu : ∀ i, CurvedChange D dst ρ h Y g i m (r i) (v₀ i)) (a : ℕ)
    {c : Chart n M} {x : R n} (hx : x ∈ c.val.target) :
    pullback h (curvedBatch D dst a Y v₀) c x =
      pullback h Y c x + Weight ρ a (c.val.symm x) • g c x := by
  have hb_sm := curvedBatch_smooth H hY hmap hu a
  by_cases hact : ∃ i, Active D a (c.val.symm x) i
  · obtain ⟨i, hi⟩ := hact
    rw [weight_active H hρ hi]
    have hpl_sm := curvedPlace_smooth hY (hu i).smooth (hu i).off (hmap i) (hu i).target
    have hgm := curvedBatch_germ (dst := dst) (Y := Y) H hi (fun l => (hu l).off)
    rw [pullback_congr_germ hh hb_sm hpl_sm hx hgm]
    exact (hu i).delta c x hx hi.2
  · have hgm := curvedBatch_empty (D := D) (dst := dst) (Y := Y) (v₀ := v₀) hact
    rw [weight_empty hρ hact, zero_smul, add_zero]
    exact pullback_congr_germ hh hb_sm hY hx hgm

/-- Curved `(n + 2)`-round induction: solves `pullback h Y = pullback h f + partialWeight ρ b • g`
inside any desired `CurvedBox D dst m r f`. -/
theorem curved_rounds
    [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {C D : Cover n M} {dst : ℕ → Chart q N} {ρ : Partition n M} {h : Tensors q N} {f : M → N}
    (H : Refinement C D) (hh : SmoothTensor h) (hρ : Inside ρ D)
    (hf : Curved.Smooth n q f) (hmap : ∀ i, MapsTo f (D.L i) (dst i).val.source)
    (S : ∀ i, CurvedMachine n (h (dst i)) k)
    (hfit : ∀ i, ∀ x ∈ outer D i, (x, jet k (Curved.inCharts f (D.chart i) (dst i)) x) ∈ (S i).domain)
    (b : ℕ) (hm : k + 1 ≤ m) (r : Gauge) :
    ∃ (l : ℕ) (s : Gauge), ∀ g : Tensors n M, SmoothTensor g → Box D l s g →
      ∃ Y : M → N, Curved.Smooth n q Y ∧ CurvedBox D dst m r f Y ∧
        ∀ c : Chart n M, ∀ x ∈ c.val.target,
          pullback h Y c x = pullback h f c x + partialWeight ρ b (c.val.symm x) • g c x := by
  induction b generalizing m r with
  | zero =>
    refine ⟨m, r, fun g _ _ => ⟨f, hf, fun i => ⟨hmap i, fun p _ a _ => ?_⟩, ?_⟩⟩
    · rw [sub_self]
      change ‖iteratedFDeriv ℝ a (0 : R n → R q) _‖ ≤ _
      simpa using (r i).property.le
    · intro c x _
      simp [partialWeight]
  | succ a ih =>
    obtain ⟨t, ht⟩ := curved_transfer hf hmap m r
    choose ε hε using fun i => curved_one_patch hh hρ hf hmap S hfit hm i (half t i)
    obtain ⟨l, s, hs⟩ := ih (m := max m (sharpLoss k m)) (hm.trans (le_max_left _ _))
      (meet (meet r (half t)) ε)
    refine ⟨max l (sharpLoss k m), meet s ε, ?_⟩
    intro g hg hb
    obtain ⟨Y, hY, hYbox, hstep⟩ := hs g hg hb.left
    have hY_r : CurvedBox D dst m r f Y := hYbox.left.mono le_rfl (fun _ => min_le_left _ _)
    have hY_t : CurvedBox D dst m (half t) f Y := hYbox.left.mono le_rfl (fun _ => min_le_right _ _)
    have hY_ε : CurvedBox D dst (sharpLoss k m) ε f Y := hYbox.right
    choose v₀ hv₀ using fun i => hε i hY hg (hYbox i).1 (hY_ε i).2 (hb.right i)
    let Y' := curvedBatch D dst a Y v₀
    have hY'_sm : Curved.Smooth n q Y' := curvedBatch_smooth H hY (fun i => (hYbox i).1) hv₀ a
    have hY'_box : CurvedBox D dst m r f Y' := by
      intro j
      suffices hall : ∀ p ∈ D.L j, Y' p ∈ (dst j).val.source ∧
          Control m (Curved.inCharts Y' (D.chart j) (dst j) -
            Curved.inCharts f (D.chart j) (dst j)) ((D.chart j).val p) (r j).val from
        ⟨fun p hp => (hall p hp).1, fun p hp => (hall p hp).2⟩
      intro p hp
      by_cases hact : ∃ i, Active D a p i
      · obtain ⟨i, hi⟩ := hact
        have hY'_map_i : MapsTo Y' (D.L i) (dst i).val.source := by
          intro z hz
          have hgm := curvedBatch_germ (dst := dst) (Y := Y) H ⟨hi.1, hz⟩ (fun l' => (hv₀ l').off)
          change curvedBatch D dst a Y v₀ z ∈ (dst i).val.source
          rw [hgm.eq_of_nhds, curvedPlace, ite_eq_left ⟨D.inside i hz, (hYbox i).1 hz⟩]
          have h1 := (hv₀ i).target ((D.chart i).val z) ⟨z, hz, rfl⟩
          exact (dst i).val.map_target (by
            simpa [Curved.inCharts, (D.chart i).val.left_inv (D.inside i hz)] using h1)
        have hctrl_i : ∀ z ∈ D.L i, Control m
            (Curved.inCharts Y' (D.chart i) (dst i) - Curved.inCharts f (D.chart i) (dst i))
            ((D.chart i).val z) (t i).val := by
          intro z hz
          have hgm := curvedBatch_germ (dst := dst) (Y := Y) H ⟨hi.1, hz⟩ (fun l' => (hv₀ l').off)
          have hdom_Y := Curved.Atlas.at_dom (D.inside i hz) ((hYbox i).1 hz)
          have hpl_germ := curvedPlace_inCharts_germ hY (hv₀ i).smooth hdom_Y
            ((hv₀ i).target _ ⟨z, hz, rfl⟩)
          have htend : Tendsto (D.chart i).val.symm (𝓝 ((D.chart i).val z)) (𝓝 z) := by
            have := ((D.chart i).val.symm.continuousAt ((D.chart i).val.map_source (D.inside i hz))).tendsto
            rwa [(D.chart i).val.left_inv (D.inside i hz)] at this
          have h1 : Curved.inCharts Y' (D.chart i) (dst i) =ᶠ[𝓝 ((D.chart i).val z)]
              Curved.inCharts (curvedPlace (D.chart i) (dst i) Y (v₀ i)) (D.chart i) (dst i) :=
            (hgm.comp_tendsto htend).mono fun _ hw => congrArg (dst i).val hw
          have hic_eq : Curved.inCharts Y' (D.chart i) (dst i) =ᶠ[𝓝 ((D.chart i).val z)]
              Curved.inCharts Y (D.chart i) (dst i) + v₀ i :=
            h1.trans hpl_germ
          have hsub_eq : (Curved.inCharts Y' (D.chart i) (dst i) -
              Curved.inCharts f (D.chart i) (dst i)) =ᶠ[𝓝 ((D.chart i).val z)]
              (Curved.inCharts Y (D.chart i) (dst i) - Curved.inCharts f (D.chart i) (dst i)) + v₀ i := by
            filter_upwards [hic_eq] with y hy
            simp only [Pi.sub_apply, Pi.add_apply, hy]
            abel
          have hdom_f := Curved.Atlas.at_dom (D.inside i hz) (hmap i hz)
          have hsum_ctrl := ((hY_t i).2 z hz).add ((hv₀ i).small ((D.chart i).val z))
            ((Curved.Atlas.reg hY hdom_Y).atPt.sub (Curved.Atlas.reg hf hdom_f).atPt)
            (hv₀ i).smooth.contDiffAt
          refine (hsum_ctrl.mono le_rfl (by change (t i).val / 2 + (t i).val / 2 ≤ (t i).val; linarith)).congr
            hsub_eq.symm
        exact ht i j p hi.2 hp Y' hY'_sm hY'_map_i hctrl_i
      · have hgm := curvedBatch_empty (D := D) (dst := dst) (Y := Y) (v₀ := v₀) hact
        refine ⟨by change curvedBatch D dst a Y v₀ p ∈ _; rw [hgm.eq_of_nhds]; exact (hY_r j).1 hp, ?_⟩
        have htend : Tendsto (D.chart j).val.symm (𝓝 ((D.chart j).val p)) (𝓝 p) := by
          have := ((D.chart j).val.symm.continuousAt ((D.chart j).val.map_source (D.inside j hp))).tendsto
          rwa [(D.chart j).val.left_inv (D.inside j hp)] at this
        have hsub_eq : (Curved.inCharts Y' (D.chart j) (dst j) -
            Curved.inCharts f (D.chart j) (dst j)) =ᶠ[𝓝 ((D.chart j).val p)]
            (Curved.inCharts Y (D.chart j) (dst j) - Curved.inCharts f (D.chart j) (dst j)) := by
          filter_upwards [hgm.comp_tendsto htend] with y hy
          have hy' : curvedBatch D dst a Y v₀ ((D.chart j).val.symm y) =
              Y ((D.chart j).val.symm y) := hy
          simp only [Y', Pi.sub_apply, Curved.inCharts, Function.comp_apply, hy']
        exact ((hY_r j).2 p hp).congr hsub_eq.symm
    refine ⟨Y', hY'_sm, hY'_box, fun c x hx => ?_⟩
    rw [curvedBatch_delta H hh hρ hY (fun i => (hYbox i).1) hv₀ a hx, hstep c x hx,
      partialWeight, partialWeight, Finset.sum_range_succ, add_smul, add_assoc]

/-! ### 4. Main Theorem: Curved-Target Smooth Local Openness -/

/-- Nonlinear smooth local openness `CurvedLocallyOpen n q h U` for any arbitrary-signature
smooth ambient 2-tensor `h` and any `Curved.Generic n q U ∧ Curved.Inverts n h U`. -/
theorem curved_locally_open
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    [T2Space N] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {U : Set (M → N)}
    (hh : SmoothTensor h) (hG : Curved.Generic n q U) (hI : Curved.Inverts n h U) :
    CurvedLocallyOpen n q h U := by
  obtain ⟨a, b, Ω, r, hreg, hdom, hinv⟩ := hI
  intro f hf v
  have hf_sm : Curved.Smooth n q f := hG.1 f hf
  obtain ⟨w, hw⟩ := hG.2.1 f hf
  -- Build a graph-adapted cover `C` of `M` where `f (C.L i) ⊆ (centerChart q (f (u i))).source`
  let W_open : M → Set M := fun p => f ⁻¹' (chartAt (R q) (f p)).source
  obtain ⟨C, u_pts, hC_sub⟩ := Curved.Atlas.adapted n M W_open
    (fun p => hf_sm.1.isOpen_preimage _ (chartAt (R q) (f p)).open_source)
    (fun p => mem_chart_source (R q) (f p))
  -- Refine `C` to an `(n + 2)`-colored cover `D`
  obtain ⟨D, Href⟩ := refine_cover C
  obtain ⟨ρ, hρ⟩ := D.split
  let dst : ℕ → Chart q N := fun i => Curved.Atlas.centerChart q (f (u_pts (parent i)))
  have hmap : ∀ i, MapsTo f (D.L i) (dst i).val.source := fun i p hp =>
    hC_sub (parent i) (interior_subset (C.nested (parent i) (Href.inside i hp)))
  let k := max a b
  let S : ∀ i, CurvedMachine n (h (dst i)) k :=
    fun i => chartMachine hh hG hreg hinv (D.chart i) (dst i)
  have hfit : ∀ i, ∀ x ∈ outer D i,
      (x, jet k (Curved.inCharts f (D.chart i) (dst i)) x) ∈ (S i).domain := by
    rintro i _ ⟨p, hp, rfl⟩
    have hdom_p := Curved.Atlas.at_dom (D.inside i hp) (hmap i hp)
    refine ⟨hdom_p.1, ?_, ?_⟩
    · rw [value_jet]
      exact (dst i).val.map_source hdom_p.2
    · have htr : truncateTower (le_max_left a b) (jet k (Curved.inCharts f (D.chart i) (dst i))
          ((D.chart i).val p)) = jet a (Curved.inCharts f (D.chart i) (dst i)) ((D.chart i).val p) := by
        funext l; rfl
      rw [htr]
      exact hdom f hf (D.chart i) (dst i) _ hdom_p
  obtain ⟨rv, hrv⟩ := curved_to_window hf_sm hmap v
  obtain ⟨rw_, hrw⟩ := curved_to_window hf_sm hmap w
  let m := max (k + 1) (max v.order w.order)
  obtain ⟨l, s, Hs⟩ := curved_rounds Href hh hρ hf_sm hmap S hfit (n + 2)
    (le_max_left (k + 1) (max v.order w.order)) (meet rv rw_)
  refine ⟨tests D l s, fun g hg hclose => ?_⟩
  have hpf : SmoothTensor (pullback h f) := pullback_smooth hh hf_sm
  obtain ⟨Y, hY_sm, hY_box, hY_eq⟩ := Hs (g - pullback h f) (hg.sub hpf) (from_close hpf hg hclose)
  have hY_v : Curved.Close v Y :=
    hrv Y hY_sm (hY_box.mono ((le_max_left v.order w.order).trans (le_max_right _ _))
      (fun _ => min_le_left _ _))
  have hY_w : Curved.Close w Y :=
    hrw Y hY_sm (hY_box.mono ((le_max_right v.order w.order).trans (le_max_right _ _))
      (fun _ => min_le_right _ _))
  refine ⟨Y, hw Y hY_sm hY_w, hY_v, fun c x hx => ?_⟩
  rw [hY_eq c x hx, full Href hρ, one_smul, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

end Gromov.CurvedNonlinear
end
