import gromov.curved_nonlinear.statement

/-!
Independent audit of all new public definitions in `42-curved-nonlinear` against Mathlib.
Run `lake env lean --root=42-nonlinear/lean 42-nonlinear/lean/gromov/curved_nonlinear/statement_audit.lean` before proving the main theorems.
The audited library does not import this file.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov Gromov.Targets Gromov.Curved Gromov.CurvedNonlinear

namespace CurvedNonlinearAudit

variable {n q : ℕ}

/-! ### 1. Curved smoothness vs Mathlib `ContMDiff` -/

section SmoothEquiv

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (R n) M] [ChartedSpace (R q) N]
  [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]

/-- `Curved.Smooth n q f` is equivalent to Mathlib's `ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f`. -/
theorem smooth_iff_contMDiff {f : M → N} :
    Curved.Smooth n q f ↔ ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f := by
  constructor
  · rintro ⟨hcont, hcharts⟩ p
    let c : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    let d : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
    have hp : p ∈ c.val.source := mem_chart_source _ _
    have hfp : f p ∈ d.val.source := mem_chart_source _ _
    have hdom : c.val p ∈ Curved.domain f c d := by
      refine ⟨c.val.map_source hp, ?_⟩
      change f (c.val.symm (c.val p)) ∈ d.val.source
      rwa [c.val.left_inv hp]
    have hopen : IsOpen (Curved.domain f c d) :=
      c.val.symm.isOpen_inter_preimage (hcont.isOpen_preimage _ d.val.open_source)
    have hcd : ContDiffAt ℝ ∞ (Curved.inCharts f c d) (c.val p) :=
      (hcharts c d).contDiffAt (hopen.mem_nhds hdom)
    rw [contMDiffAt_iff]
    refine ⟨hcont.continuousAt, ?_⟩
    simpa only [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Curved.inCharts, c, d, range_id,
      contDiffWithinAt_univ] using hcd
  · intro h
    refine ⟨h.continuous, fun c d x hx => ?_⟩
    let p := c.val.symm x
    have hfp : f p ∈ d.val.source := hx.2
    have h1 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c.val.symm x :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hx.1
    have h2 : ContMDiffAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) ∞ d.val (f p) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hfp
    have h3 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (d.val ∘ f ∘ c.val.symm) x :=
      h2.comp x ((h p).comp x h1)
    exact (contMDiffAt_iff_contDiffAt.mp h3).contDiffWithinAt

end SmoothEquiv

/-! ### 2. Chart independence, Mathlib `mfderiv`, and `SmoothTensor` for `pullback` -/

section PullbackAudit

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (R n) M] [ChartedSpace (R q) N]
  [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]

lemma mul_sum_mul {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    c * (∑ a, f a) * (∑ b, g b) = ∑ a, ∑ b, c * f a * g b := by
  calc
    c * (∑ a, f a) * (∑ b, g b) = (∑ a, c * f a) * (∑ b, g b) := by
      congr 1
      exact Finset.mul_sum ..
    _ = ∑ a, (c * f a) * (∑ b, g b) := Finset.sum_mul ..
    _ = ∑ a, ∑ b, c * f a * g b := Finset.sum_congr rfl fun a _ => Finset.mul_sum ..

omit [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N] in
lemma domain_isOpen {f : M → N} (hf : Continuous f) (c : Chart n M) (d : Chart q N) :
    IsOpen (Curved.domain f c d) :=
  c.val.symm.isOpen_inter_preimage (hf.isOpen_preimage _ d.val.open_source)

omit [IsManifold 𝓘(ℝ, R q) ∞ N] in
lemma contract_chain {h : Tensors q N} (hh : SmoothTensor h)
    {d e : Chart q N} {y : R q} (hy : y ∈ d.val.target) (he : d.val.symm y ∈ e.val.source)
    (u v : R q) :
    Curved.contract (h d y) u v =
      Curved.contract (h e (e.val (d.val.symm y)))
        (fderiv ℝ (e.val ∘ d.val.symm) y u) (fderiv ℝ (e.val ∘ d.val.symm) y v) := by
  let L := fderiv ℝ (e.val ∘ d.val.symm) y
  have hL (w : R q) (a : Fin q) : L w a = ∑ k, w k * J d e y k a := by
    conv_lhs => rw [← basis_sum w]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, J, L]
  simp only [Curved.contract]
  have h1 : (∑ a, ∑ b, h d y a b * u a * v b) =
      ∑ a, ∑ b, ∑ r, ∑ s,
        h e (e.val (d.val.symm y)) r s * (u a * J d e y a r) * (v b * J d e y b s) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hh.2.2 d e y hy he a b, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : (∑ r, ∑ s, h e (e.val (d.val.symm y)) r s * L u r * L v s) =
      ∑ r, ∑ s, ∑ a, ∑ b,
        h e (e.val (d.val.symm y)) r s * (u a * J d e y a r) * (v b * J d e y b s) := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hL u r, hL v s]
    exact mul_sum_mul _ _ _
  rw [h1, h2]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
/-- `pullback h f` is independent of the choice of target chart `d` containing `f (c⁻¹ x)`. -/
theorem pullback_chart_indep {h : Tensors q N} (hh : SmoothTensor h)
    {f : M → N} (hf : Curved.Smooth n q f)
    {c : Chart n M} {d : Chart q N} {x : R n} (hx : x ∈ Curved.domain f c d) :
    pullback h f c x = Curved.induced (h d) (Curved.inCharts f c d) x := by
  let p := c.val.symm x
  let d₀ : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
  have hfp₀ : f p ∈ d₀.val.source := mem_chart_source _ _
  have hdom₀ : x ∈ Curved.domain f c d₀ := ⟨hx.1, hfp₀⟩
  have hdiff₀ : DifferentiableAt ℝ (Curved.inCharts f c d₀) x :=
    ((hf.2 c d₀).contDiffAt ((domain_isOpen hf.1 c d₀).mem_nhds hdom₀)).differentiableAt (by simp)
  have htr : ContDiffAt ℝ ∞ (d.val ∘ d₀.val.symm) (d₀.val (f p)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) ∞ d₀.val.symm (d₀.val (f p)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d₀.property)
        (d₀.val.map_source hfp₀)
    have h2 : ContMDiffAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) ∞ d.val (f p) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hx.2
    have h3 : ContMDiffAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) ∞ (d.val ∘ d₀.val.symm) (d₀.val (f p)) := by
      have h2' : ContMDiffAt 𝓘(ℝ, R q) 𝓘(ℝ, R q) ∞ d.val (d₀.val.symm (d₀.val (f p))) := by
        rwa [d₀.val.left_inv hfp₀]
      exact h2'.comp (d₀.val (f p)) h1
    exact contMDiffAt_iff_contDiffAt.mp h3
  have heq : Curved.inCharts f c d =ᶠ[𝓝 x] (d.val ∘ d₀.val.symm) ∘ Curved.inCharts f c d₀ := by
    filter_upwards [(domain_isOpen hf.1 c d₀).eventually_mem hdom₀] with y hy
    change d.val (f (c.val.symm y)) = d.val (d₀.val.symm (d₀.val (f (c.val.symm y))))
    rw [d₀.val.left_inv hy.2]
  have hderiv : fderiv ℝ (Curved.inCharts f c d) x =
      (fderiv ℝ (d.val ∘ d₀.val.symm) (d₀.val (f p))).comp (fderiv ℝ (Curved.inCharts f c d₀) x) := by
    rw [heq.fderiv_eq]
    exact fderiv_comp x (htr.differentiableAt (by simp)) hdiff₀
  funext i j
  change Curved.contract (h d₀ (d₀.val (f p)))
      (fderiv ℝ (Curved.inCharts f c d₀) x (basisVector i))
      (fderiv ℝ (Curved.inCharts f c d₀) x (basisVector j)) =
    Curved.contract (h d (d.val (f p)))
      (fderiv ℝ (Curved.inCharts f c d) x (basisVector i))
      (fderiv ℝ (Curved.inCharts f c d) x (basisVector j))
  rw [contract_chain (e := d) hh (d₀.val.map_source hfp₀)
      (by rw [d₀.val.left_inv hfp₀]; exact hx.2),
    d₀.val.left_inv hfp₀, hderiv]
  rfl

omit [IsManifold 𝓘(ℝ, R n) ∞ M] in
/-- Bilinear evaluation of `pullback h f` matches contraction of `h` on tangent pushforwards
(and hence Mathlib's `mfderiv`). -/
theorem pullback_bilinear {h : Tensors q N} (hh : SmoothTensor h)
    {f : M → N} (hf : Curved.Smooth n q f)
    {c : Chart n M} {d : Chart q N} {x : R n} (hx : x ∈ Curved.domain f c d)
    (v w : R n) :
    (∑ i, ∑ j, v i * w j * pullback h f c x i j) =
      Curved.contract (h d (Curved.inCharts f c d x))
        (fderiv ℝ (Curved.inCharts f c d) x v) (fderiv ℝ (Curved.inCharts f c d) x w) := by
  rw [pullback_chart_indep hh hf hx]
  let D := fderiv ℝ (Curved.inCharts f c d) x
  have hD (z : R n) (a : Fin q) : D z a = ∑ i, z i * D (basisVector i) a := by
    conv_lhs => rw [← basis_sum z]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Curved.induced, Curved.contract]
  have h1 : (∑ i, ∑ j, v i * w j * ∑ a, ∑ b,
        h d (Curved.inCharts f c d x) a b * D (basisVector i) a * D (basisVector j) b) =
      ∑ i, ∑ j, ∑ a, ∑ b,
        h d (Curved.inCharts f c d x) a b * (v i * D (basisVector i) a) *
          (w j * D (basisVector j) b) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : (∑ a, ∑ b, h d (Curved.inCharts f c d x) a b * D v a * D w b) =
      ∑ a, ∑ b, ∑ i, ∑ j,
        h d (Curved.inCharts f c d x) a b * (v i * D (basisVector i) a) *
          (w j * D (basisVector j) b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hD v a, hD w b]
    exact mul_sum_mul _ _ _
  rw [h1, h2]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- Exact agreement with Mathlib's manifold derivative `mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) f p`. -/
theorem pullback_mfderiv {h : Tensors q N} (hh : SmoothTensor h)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f) (p : M)
    (v w : TangentSpace 𝓘(ℝ, R n) p) :
    let c : Chart n M := ⟨chartAt (R n) p, chart_mem_atlas _ _⟩
    let d : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
    let Tc := tangentSpaceCastModel 𝓘(ℝ, R n) p
    let Td := tangentSpaceCastModel 𝓘(ℝ, R q) (f p)
    (∑ i, ∑ j, Tc v i * Tc w j * pullback h f c (c.val p) i j) =
      Curved.contract (h d (d.val (f p)))
        (Td (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) f p v))
        (Td (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) f p w)) := by
  intro c d Tc Td
  have hp : p ∈ c.val.source := mem_chart_source _ _
  have hfp : f p ∈ d.val.source := mem_chart_source _ _
  have hdom : c.val p ∈ Curved.domain f c d := by
    refine ⟨c.val.map_source hp, ?_⟩
    change f (c.val.symm (c.val p)) ∈ d.val.source
    rwa [c.val.left_inv hp]
  rw [pullback_bilinear hh (smooth_iff_contMDiff.mpr hf) hdom]
  have hmd := (hf p).mdifferentiableAt (by simp)
  have h1 : Td (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) f p v) =
      fderiv ℝ (Curved.inCharts f c d) (c.val p) (Tc v) := by
    rw [mfderiv, ite_eq_left hmd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Td, Tc,
      writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      Curved.inCharts, c, d]
  have h2 : Td (mfderiv 𝓘(ℝ, R n) 𝓘(ℝ, R q) f p w) =
      fderiv ℝ (Curved.inCharts f c d) (c.val p) (Tc w) := by
    rw [mfderiv, ite_eq_left hmd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Td, Tc,
      writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      Curved.inCharts, c, d]
  have hin : Curved.inCharts f c d (c.val p) = d.val (f p) := by
    simp only [Curved.inCharts, Function.comp_apply, c.val.left_inv hp]
  rw [h1, h2, hin]

/-- Pullback of a smooth symmetric tensor along a smooth map is a `SmoothTensor`
(smooth, symmetric, and covariant under source chart transitions). -/
theorem pullback_smoothTensor {h : Tensors q N} (hh : SmoothTensor h)
    {f : M → N} (hf : Curved.Smooth n q f) : SmoothTensor (n := n) (pullback h f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c x hx
    let p := c.val.symm x
    let d : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
    have hdom : x ∈ Curved.domain f c d := ⟨hx, mem_chart_source _ _⟩
    have heq : pullback h f c =ᶠ[𝓝 x] Curved.induced (h d) (Curved.inCharts f c d) := by
      filter_upwards [(domain_isOpen hf.1 c d).eventually_mem hdom] with y hy
      exact pullback_chart_indep hh hf hy
    have hX : ContDiffAt ℝ ∞ (Curved.inCharts f c d) x :=
      (hf.2 c d).contDiffAt ((domain_isOpen hf.1 c d).mem_nhds hdom)
    have hH : ContDiffAt ℝ ∞ (h d) (Curved.inCharts f c d x) :=
      (hh.1 d).contDiffAt (d.val.open_target.mem_nhds (d.val.map_source hdom.2))
    have hind : ContDiffAt ℝ ∞ (Curved.induced (h d) (Curved.inCharts f c d)) x := by
      refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
      change ContDiffAt ℝ ∞ (fun y => ∑ a, ∑ b,
        h d (Curved.inCharts f c d y) a b *
          fderiv ℝ (Curved.inCharts f c d) y (basisVector i) a *
          fderiv ℝ (Curved.inCharts f c d) y (basisVector j) b) x
      refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
      have hab : ContDiffAt ℝ ∞ (fun y => h d (Curved.inCharts f c d y) a b) x :=
        (contDiffAt_pi.mp (contDiffAt_pi.mp (hH.comp x hX) a) b)
      have hdi : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (Curved.inCharts f c d) y (basisVector i) a) x :=
        contDiffAt_pi.mp ((hX.fderiv_right (by simp)).clm_apply contDiffAt_const) a
      have hdj : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (Curved.inCharts f c d) y (basisVector j) b) x :=
        contDiffAt_pi.mp ((hX.fderiv_right (by simp)).clm_apply contDiffAt_const) b
      exact (hab.mul hdi).mul hdj
    exact (hind.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro c x hx i j
    let p := c.val.symm x
    let d : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
    have hdom : x ∈ Curved.domain f c d := ⟨hx, mem_chart_source _ _⟩
    rw [pullback_chart_indep hh hf hdom]
    exact Curved.contract_comm
      (fun a b => hh.2.1 d _ (d.val.map_source hdom.2) a b) _ _
  · intro c c' x hx hc' i j
    let p := c.val.symm x
    let d : Chart q N := ⟨chartAt (R q) (f p), chart_mem_atlas _ _⟩
    have hfp : f p ∈ d.val.source := mem_chart_source _ _
    have hdom : x ∈ Curved.domain f c d := ⟨hx, hfp⟩
    have hx' : c'.val p ∈ Curved.domain f c' d := by
      refine ⟨c'.val.map_source hc', ?_⟩
      change f (c'.val.symm (c'.val p)) ∈ d.val.source
      rwa [c'.val.left_inv hc']
    rw [pullback_chart_indep hh hf hdom]
    have htr : ContDiffAt ℝ ∞ (c'.val ∘ c.val.symm) x := by
      have h1 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c.val.symm x :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hx
      have h2 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c'.val p :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c'.property) hc'
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp x h1)
    have hdiff' : DifferentiableAt ℝ (Curved.inCharts f c' d) (c'.val p) :=
      ((hf.2 c' d).contDiffAt ((domain_isOpen hf.1 c' d).mem_nhds hx')).differentiableAt (by simp)
    have heq : Curved.inCharts f c d =ᶠ[𝓝 x] Curved.inCharts f c' d ∘ (c'.val ∘ c.val.symm) := by
      have hov : IsOpen (c.val.target ∩ c.val.symm ⁻¹' c'.val.source) :=
        c.val.symm.isOpen_inter_preimage c'.val.open_source
      filter_upwards [hov.eventually_mem ⟨hx, hc'⟩] with y hy
      change d.val (f (c.val.symm y)) = d.val (f (c'.val.symm (c'.val (c.val.symm y))))
      rw [c'.val.left_inv hy.2]
    have hderiv : fderiv ℝ (Curved.inCharts f c d) x =
        (fderiv ℝ (Curved.inCharts f c' d) (c'.val p)).comp (fderiv ℝ (c'.val ∘ c.val.symm) x) := by
      rw [heq.fderiv_eq]
      exact fderiv_comp x hdiff' (htr.differentiableAt (by simp))
    have hin : Curved.inCharts f c d x = Curved.inCharts f c' d (c'.val p) := by
      change d.val (f p) = d.val (f (c'.val.symm (c'.val p)))
      rw [c'.val.left_inv hc']
    change Curved.contract (h d (Curved.inCharts f c d x))
        (fderiv ℝ (Curved.inCharts f c d) x (basisVector i))
        (fderiv ℝ (Curved.inCharts f c d) x (basisVector j)) = _
    rw [hin, hderiv]
    exact (pullback_bilinear hh hf hx'
      (fderiv ℝ (c'.val ∘ c.val.symm) x (basisVector i))
      (fderiv ℝ (c'.val ∘ c.val.symm) x (basisVector j))).symm

end PullbackAudit

/-! ### 3. Curved first variation, Euclidean recovery, second-order vanishing, and arbitrary signature -/

section RemainderAudit

/-- Curved first variation matches Mathlib's `HasDerivAt`. -/
theorem curved_first_variation {h : R q → Mat q} {X V : R n → R q} {x : R n}
    (hh : DifferentiableAt ℝ h (X x)) (hX : DifferentiableAt ℝ X x)
    (hV : DifferentiableAt ℝ V x) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => Curved.induced h (X + t • V) x i j)
      (Curved.change h X V x i j) 0 :=
  Curved.first_variation hh hX hV i j

/-- For the flat Euclidean metric `euclMetric q`, `Curved.induced`, `Curved.change`, and
`curvedRemainder` recover `Nash.phi`, `Targets.variation`, and the exact quadratic `Nash.phi Y`. -/
theorem euclidean_recovery (X Y : R n → R q) (x : R n)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    Curved.induced (euclMetric q) X x = Nash.phi X x ∧
    Curved.change (euclMetric q) X Y x = Targets.variation X Y x ∧
    curvedRemainder (euclMetric q) X Y x = Nash.phi Y x := by
  have hcon (u v : R q) : Curved.contract (euclMetric q (X x)) u v = ∑ r, u r * v r := by
    simp [Curved.contract, euclMetric]
  have hphi (Z : R n → R q) (i j : Fin n) :
      Nash.phi Z x i j = ∑ r, fderiv ℝ Z x (basisVector i) r * fderiv ℝ Z x (basisVector j) r := by
    simp [Nash.phi, Nash.pair, Nash.gram, Nash.gramLinear]
  have h1 : Curved.induced (euclMetric q) X x = Nash.phi X x := by
    funext i j
    rw [Curved.induced, hcon, hphi]
  have h2 : Curved.change (euclMetric q) X Y x = Targets.variation X Y x := by
    funext i j
    have hd : fderiv ℝ (euclMetric q) (X x) = 0 := fderiv_const_apply _
    have hd0 : fderiv ℝ (euclMetric q) (X x) (Y x) = 0 := by rw [hd]; rfl
    simp only [Curved.change, hd0, Pi.zero_apply,
      Targets.variation, Curved.contract, euclMetric, zero_mul,
      ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  refine ⟨h1, h2, ?_⟩
  funext i j
  have hadd : ∀ k : Fin n, fderiv ℝ (X + Y) x (basisVector k) =
      fderiv ℝ X x (basisVector k) + fderiv ℝ Y x (basisVector k) := fun k => by
    rw [fderiv_add hX hY]; rfl
  simp only [curvedRemainder, Pi.sub_apply, h1, h2, Curved.induced, hadd, hphi,
    Curved.contract, euclMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Targets.variation, Pi.add_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- For any smooth curved metric `h`, `curvedRemainder h X (t • Y)` has zero first
derivative at `t = 0` (confirming true second-order Taylor remainder behavior). -/
theorem curvedRemainder_zero_deriv {h : R q → Mat q} {X Y : R n → R q} {x : R n}
    (hh : DifferentiableAt ℝ h (X x)) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => curvedRemainder h X (t • Y) x i j) 0 0 := by
  have hlin (t : ℝ) : Curved.change h X (t • Y) x i j = t * Curved.change h X Y x i j := by
    have hD (k : Fin n) : fderiv ℝ (t • Y) x (basisVector k) =
        t • fderiv ℝ Y x (basisVector k) := by
      rw [fderiv_const_smul hY]; rfl
    simp only [Curved.change, Pi.smul_apply, map_smul, hD, Curved.contract,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h1 := Curved.first_variation hh hX hY i j
  have h2 := hasDerivAt_const (0 : ℝ) (Curved.induced h X x i j)
  have h3 := (hasDerivAt_id (0 : ℝ)).mul_const (Curved.change h X Y x i j)
  have hsub := (h1.sub h2).sub h3
  simp only [sub_zero, one_mul, sub_self] at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp only [curvedRemainder, Pi.sub_apply, hlin, id_eq])

/-- Indefinite Lorentzian signature `diag(-1, 1, ..., 1)` on `R (q + 1)` satisfies
`Curved.PseudoMetric` (confirming arbitrary-signature applicability). -/
def minkowski (q : ℕ) : Tensors (q + 1) (R (q + 1)) :=
  fun c x i j =>
    let L := fderiv ℝ c.val.symm x
    ∑ a : Fin (q + 1), (if a = 0 then (-1 : ℝ) else 1) * L (basisVector i) a * L (basisVector j) a

theorem minkowski_pseudoMetric (q : ℕ) : Curved.PseudoMetric (minkowski q) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c x hx
    have hcs : ContDiffAt ℝ ∞ c.val.symm x :=
      contMDiffAt_iff_contDiffAt.mp (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas c.property) hx)
    refine (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ContDiffAt.sum fun a _ => ?_).contDiffWithinAt
    have hdi : ContDiffAt ℝ ∞ (fun y => fderiv ℝ c.val.symm y (basisVector i) a) x :=
      contDiffAt_pi.mp ((hcs.fderiv_right (by simp)).clm_apply contDiffAt_const) a
    have hdj : ContDiffAt ℝ ∞ (fun y => fderiv ℝ c.val.symm y (basisVector j) a) x :=
      contDiffAt_pi.mp ((hcs.fderiv_right (by simp)).clm_apply contDiffAt_const) a
    exact (contDiffAt_const.mul hdi).mul hdj
  · intro c x _ i j
    refine Finset.sum_congr rfl fun a _ => by ring
  · intro c d x hx hd i j
    have hc : ContDiffAt ℝ ∞ c.val.symm x :=
      contMDiffAt_iff_contDiffAt.mp (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas c.property) hx)
    have hds : ContDiffAt ℝ ∞ d.val.symm (d.val (c.val.symm x)) :=
      contMDiffAt_iff_contDiffAt.mp (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas d.property) (d.val.map_source hd))
    have htr : ContDiffAt ℝ ∞ (d.val ∘ c.val.symm) x := by
      have h2 : ContMDiffAt 𝓘(ℝ, R (q + 1)) 𝓘(ℝ, R (q + 1)) ∞ d.val (c.val.symm x) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas d.property) hd
      have h1 : ContMDiffAt 𝓘(ℝ, R (q + 1)) 𝓘(ℝ, R (q + 1)) ∞ c.val.symm x :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hx
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp x h1)
    have heq : c.val.symm =ᶠ[𝓝 x] d.val.symm ∘ (d.val ∘ c.val.symm) := by
      have hov : IsOpen (c.val.target ∩ c.val.symm ⁻¹' d.val.source) :=
        c.val.symm.isOpen_inter_preimage d.val.open_source
      filter_upwards [hov.eventually_mem ⟨hx, hd⟩] with y hy
      exact (d.val.left_inv hy.2).symm
    have hderiv : fderiv ℝ c.val.symm x =
        (fderiv ℝ d.val.symm (d.val (c.val.symm x))).comp (fderiv ℝ (d.val ∘ c.val.symm) x) := by
      rw [heq.fderiv_eq]
      exact fderiv_comp x (hds.differentiableAt (by simp)) (htr.differentiableAt (by simp))
    have hcol (k : Fin (q + 1)) (a : Fin (q + 1)) :
        fderiv ℝ c.val.symm x (basisVector k) a =
          ∑ r, J c d x k r * fderiv ℝ d.val.symm (d.val (c.val.symm x)) (basisVector r) a := by
      rw [hderiv, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [← basis_sum (fderiv ℝ (d.val ∘ c.val.symm) x (basisVector k))]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, J]
    let D := fderiv ℝ d.val.symm (d.val (c.val.symm x))
    let sgn : Fin (q + 1) → ℝ := fun a => if a = 0 then -1 else 1
    change ∑ a, sgn a * fderiv ℝ c.val.symm x (basisVector i) a *
        fderiv ℝ c.val.symm x (basisVector j) a =
      ∑ r, ∑ s, J c d x i r * J c d x j s *
        ∑ a, sgn a * D (basisVector r) a * D (basisVector s) a
    have hlhs : (∑ a, sgn a * fderiv ℝ c.val.symm x (basisVector i) a *
          fderiv ℝ c.val.symm x (basisVector j) a) =
        ∑ a, ∑ r, ∑ s, sgn a * (J c d x i r * D (basisVector r) a) *
          (J c d x j s * D (basisVector s) a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcol i a, hcol j a]
      exact mul_sum_mul _ _ _
    have hrhs : (∑ r, ∑ s, J c d x i r * J c d x j s *
          ∑ a, sgn a * D (basisVector r) a * D (basisVector s) a) =
        ∑ r, ∑ s, ∑ a, sgn a * (J c d x i r * D (basisVector r) a) *
          (J c d x j s * D (basisVector s) a) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
  · intro c x hx u hu
    let L := fderiv ℝ c.val.symm x
    have hc : ContDiffAt ℝ ∞ c.val.symm x :=
      contMDiffAt_iff_contDiffAt.mp (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas c.property) hx)
    have hci : ContDiffAt ℝ ∞ c.val (c.val.symm x) :=
      contMDiffAt_iff_contDiffAt.mp (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas c.property) (c.val.map_target hx))
    have hinv : (fderiv ℝ c.val (c.val.symm x)).comp L = ContinuousLinearMap.id ℝ _ := by
      have heq : c.val ∘ c.val.symm =ᶠ[𝓝 x] id := by
        filter_upwards [c.val.open_target.eventually_mem hx] with y hy
        exact c.val.right_inv hy
      rw [← fderiv_comp x (hci.differentiableAt (by simp)) (hc.differentiableAt (by simp)),
        heq.fderiv_eq, fderiv_id]
    have hlinj : Function.Injective L := by
      intro a b hab
      have := congrArg (fderiv ℝ c.val (c.val.symm x)) hab
      simpa only [← ContinuousLinearMap.comp_apply, hinv, ContinuousLinearMap.id_apply] using this
    have hcon (v : R (q + 1)) : Curved.contract (minkowski q c x) u v =
        ∑ a : Fin (q + 1), (if a = 0 then (-1 : ℝ) else 1) * L u a * L v a := by
      let sgn : Fin (q + 1) → ℝ := fun a => if a = 0 then -1 else 1
      have hL (z : R (q + 1)) (a : Fin (q + 1)) : L z a = ∑ i, z i * L (basisVector i) a := by
        conv_lhs => rw [← basis_sum z]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change ∑ i, ∑ j, (∑ a, sgn a * L (basisVector i) a * L (basisVector j) a) * u i * v j =
        ∑ a, sgn a * L u a * L v a
      have h1 : (∑ i, ∑ j, (∑ a, sgn a * L (basisVector i) a * L (basisVector j) a) * u i * v j) =
          ∑ i, ∑ j, ∑ a, sgn a * (u i * L (basisVector i) a) * (v j * L (basisVector j) a) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      have h2 : (∑ a, sgn a * L u a * L v a) =
          ∑ a, ∑ i, ∑ j, sgn a * (u i * L (basisVector i) a) * (v j * L (basisVector j) a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hL u a, hL v a]
        exact mul_sum_mul _ _ _
      rw [h1, h2]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    let w : R (q + 1) := fun a => (if a = 0 then (-1 : ℝ) else 1) * L u a
    let v : R (q + 1) := fderiv ℝ c.val (c.val.symm x) w
    have hLv : L v = w := by
      have heq : c.val.symm ∘ c.val =ᶠ[𝓝 (c.val.symm x)] id := by
        filter_upwards [c.val.open_source.eventually_mem (c.val.map_target hx)] with y hy
        exact c.val.left_inv hy
      have hcomp : L.comp (fderiv ℝ c.val (c.val.symm x)) = ContinuousLinearMap.id ℝ _ := by
        have h1 : fderiv ℝ (c.val.symm ∘ c.val) (c.val.symm x) =
            L.comp (fderiv ℝ c.val (c.val.symm x)) := by
          have : fderiv ℝ c.val.symm (c.val (c.val.symm x)) = L := by rw [c.val.right_inv hx]
          rw [← this]
          exact fderiv_comp (c.val.symm x)
            (by rw [c.val.right_inv hx]; exact hc.differentiableAt (by simp))
            (hci.differentiableAt (by simp))
        rw [← h1, heq.fderiv_eq, fderiv_id]
      simp only [v, ← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply]
    have hsum := hu v
    rw [hcon v, hLv] at hsum
    have hsq : ∑ a : Fin (q + 1), (L u a) ^ 2 = 0 := by
      convert hsum using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w]; split_ifs <;> ring
    have hLu0 : L u = 0 := by
      funext a
      have ha : (L u a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hsq a (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp ha
    exact hlinj (hLu0.trans (map_zero L).symm)

end RemainderAudit

/-! ### 4. Strong Whitney topology & `IsOpenMap` equivalence for `CurvedLocallyOpen` -/

section WhitneyAudit

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (R n) M] [ChartedSpace (R q) N]

/-- Smooth maps `M → N` using Mathlib's `ContMDiff`. -/
structure CurvedSource (n q : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] where
  val : M → N
  reg : ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ val

/-- Canonical smooth symmetric 2-tensors on `M` (zero off chart targets). -/
structure CanonTensor (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] where
  val : Tensors n M
  reg : SmoothTensor val
  off : ∀ d, ∀ u ∉ d.val.target, val d u = 0

def cleanT (g : Tensors n M) : Tensors n M := fun d => d.val.target.indicator (g d)

lemma cleanT_on (g : Tensors n M) : same (cleanT g) g :=
  fun _ _ hx => Set.indicator_of_mem hx _

lemma same_jetT {g g' : Tensors n M} (e : same g g')
    {c : Chart n M} {x : R n} (k : ℕ) (hx : x ∈ c.val.target) :
    jet k (g c) x = jet k (g' c) x := by
  have he : g c =ᶠ[𝓝 x] g' c := (e c).eventuallyEq_of_mem (c.val.open_target.mem_nhds hx)
  exact funext fun i => (he.iteratedFDeriv ℝ i.val).eq_of_nhds

lemma closeT_transport {g g' h h' : Tensors n M} (a : same g g') (b : same h h')
    (w : Targets.Window n M) : Targets.Close w g h ↔ Targets.Close w g' h' := by
  unfold Targets.Close
  refine forall_congr' fun i => forall_congr' fun p => forall_congr' fun hp => ?_
  have hx := (w.chart i).val.map_source (w.inside i hp)
  rw [same_jetT a w.order hx, same_jetT b w.order hx]

def canonT (g : Tensors n M) (H : SmoothTensor g) : CanonTensor n M := by
  have eq := cleanT_on g
  refine ⟨cleanT g, ⟨fun d => (H.1 d).congr (eq d), ?_, ?_⟩, fun d u hu =>
    Set.indicator_of_notMem hu _⟩
  · intro d u hu i j; rw [eq d hu]; exact H.2.1 d u hu i j
  · intro d e u hu he i j
    rw [eq d hu, eq e (e.val.map_source he)]
    exact H.2.2 d e u hu he i j

lemma canonT_eq {g h : CanonTensor n M} (e : same g.val h.val) : g = h := by
  have a : g.val = h.val := by
    funext d u
    by_cases hu : u ∈ d.val.target
    · exact e d hu
    · rw [g.off _ _ hu, h.off _ _ hu]
  cases g; cases h; congr

lemma curved_close_self {f : M → N} (w : Curved.Window n q f) : Curved.Close w f := by
  intro i y hy
  exact ⟨w.target i hy, by simpa only [sub_self, norm_zero] using w.pos i⟩

lemma curved_refine_pair {f : M → N} (u v : Curved.Window n q f) :
    ∃ w : Curved.Window n q f, ∀ g : M → N,
      Curved.Close w g → Curved.Close u g ∧ Curved.Close v g := by
  let e := Equiv.natSumNatEquivNat.symm
  let src := Sum.elim u.src v.src
  let dst := Sum.elim u.dst v.dst
  let K := Sum.elim u.K v.K
  let δ := Sum.elim u.eps v.eps
  have hc : ∀ i, IsCompact (K i) := by rintro (i | i); exact u.compact i; exact v.compact i
  have hs : ∀ i, K i ⊆ (src i).val.source := by rintro (i | i); exact u.source i; exact v.source i
  have ht : ∀ i, MapsTo f (K i) (dst i).val.source := by
    rintro (i | i); exact u.target i; exact v.target i
  have hp : ∀ i, 0 < δ i := by rintro (i | i); exact u.pos i; exact v.pos i
  let k := max u.order v.order
  let w : Curved.Window n q f :=
    ⟨k, src ∘ e, dst ∘ e, K ∘ e, fun _ => hc _,
      (u.localFinite.sumElim v.localFinite).comp_injective e.injective,
      fun _ => hs _, fun _ => ht _, δ ∘ e, fun _ => hp _⟩
  refine ⟨w, fun g hg => ?_⟩
  have h' (i : ℕ ⊕ ℕ) (y : M) (hy : y ∈ K i) (a : ℕ) (ha : a ≤ k) :
      g y ∈ (dst i).val.source ∧
      ‖jet a (Curved.inCharts f (src i) (dst i)) ((src i).val y) -
        jet a (Curved.inCharts g (src i) (dst i)) ((src i).val y)‖ < δ i := by
    have H := hg (e.symm i) y
    simp only [w, Function.comp_apply, Equiv.apply_symm_apply] at H
    obtain ⟨hgy, hnorm⟩ := H hy
    refine ⟨hgy, ?_⟩
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg
      (jet k (Curved.inCharts f (src i) (dst i)) ((src i).val y) -
        jet k (Curved.inCharts g (src i) (dst i)) ((src i).val y)))).mpr ?_ |>.trans_lt hnorm
    intro j
    exact norm_le_pi_norm (jet k (Curved.inCharts f (src i) (dst i)) ((src i).val y) -
      jet k (Curved.inCharts g (src i) (dst i)) ((src i).val y)) ⟨j.val, by omega⟩
  exact ⟨fun i y hy => h' (.inl i) y hy _ (le_max_left _ _),
    fun i y hy => h' (.inr i) y hy _ (le_max_right _ _)⟩

lemma refine_tensor_window (u v : Targets.Window n M) :
    ∃ w : Targets.Window n M, ∀ f g : Tensors n M,
      Targets.Close w f g → Targets.Close u f g ∧ Targets.Close v f g := by
  let e := Equiv.natSumNatEquivNat.symm
  let C := Sum.elim u.chart v.chart
  let K := Sum.elim u.K v.K
  let δ := Sum.elim u.eps v.eps
  have hc : ∀ i, IsCompact (K i) := by rintro (i | i); exact u.compact i; exact v.compact i
  have hi : ∀ i, K i ⊆ (C i).val.source := by rintro (i | i); exact u.inside i; exact v.inside i
  have hp : ∀ i, 0 < δ i := by rintro (i | i); exact u.pos i; exact v.pos i
  let k := max u.order v.order
  let w : Targets.Window n M :=
    ⟨k, C ∘ e, K ∘ e, fun _ => hc _, fun _ => hi _,
      (u.localFinite.sumElim v.localFinite).comp_injective e.injective, δ ∘ e, fun _ => hp _⟩
  refine ⟨w, fun f g h => ?_⟩
  have h' (i : ℕ ⊕ ℕ) (p : M) (hpi : p ∈ K i) (a : ℕ) (ha : a ≤ k) :
      ‖jet a (f (C i)) ((C i).val p) - jet a (g (C i)) ((C i).val p)‖ < δ i := by
    have H := h (e.symm i) p
    simp only [w, Function.comp_apply, Equiv.apply_symm_apply] at H
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg
      (jet k (f (C i)) ((C i).val p) - jet k (g (C i)) ((C i).val p)))).mpr ?_ |>.trans_lt (H hpi)
    intro j
    exact norm_le_pi_norm (jet k (f (C i)) ((C i).val p) -
      jet k (g (C i)) ((C i).val p)) ⟨j.val, by omega⟩
  exact ⟨fun i p hp => h' (.inl i) p hp _ (le_max_left _ _),
    fun i p hp => h' (.inr i) p hp _ (le_max_right _ _)⟩

lemma curved_recenter [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {f g : M → N} (hf : Curved.Smooth n q f) (hg : Curved.Smooth n q g)
    (w : Curved.Window n q f) (h : Curved.Close w g) :
    ∃ v : Curved.Window n q g, ∀ u : M → N, Curved.Close v u → Curved.Close w u := by
  let D (i : ℕ) (y : M) :=
    ‖jet w.order (Curved.inCharts f (w.src i) (w.dst i)) ((w.src i).val y) -
      jet w.order (Curved.inCharts g (w.src i) (w.dst i)) ((w.src i).val y)‖
  have margin (i : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ y ∈ w.K i, D i y + t ≤ w.eps i := by
    by_cases hK : (w.K i).Nonempty
    · have hd : ContinuousOn (D i) (w.K i) := by
        intro y hy
        have hsy := w.source i hy
        have hfy := w.target i hy
        have hgy := (h i y hy).1
        have hdomf : (w.src i).val y ∈ Curved.domain f (w.src i) (w.dst i) := by
          refine ⟨(w.src i).val.map_source hsy, ?_⟩
          change f ((w.src i).val.symm ((w.src i).val y)) ∈ (w.dst i).val.source
          rwa [(w.src i).val.left_inv hsy]
        have hdomg : (w.src i).val y ∈ Curved.domain g (w.src i) (w.dst i) := by
          refine ⟨(w.src i).val.map_source hsy, ?_⟩
          change g ((w.src i).val.symm ((w.src i).val y)) ∈ (w.dst i).val.source
          rwa [(w.src i).val.left_inv hsy]
        have hcf := (hf.2 (w.src i) (w.dst i)).contDiffAt
          ((domain_isOpen hf.1 (w.src i) (w.dst i)).mem_nhds hdomf)
        have hcg := (hg.2 (w.src i) (w.dst i)).contDiffAt
          ((domain_isOpen hg.1 (w.src i) (w.dst i)).mem_nhds hdomg)
        exact (((jet_smooth hcf w.order).continuousAt.sub
          (jet_smooth hcg w.order).continuousAt).norm.comp
            ((w.src i).val.continuousAt hsy)).continuousWithinAt
      obtain ⟨y, hy, hm⟩ := (w.compact i).exists_isMaxOn hK hd
      refine ⟨w.eps i - D i y, sub_pos.mpr (h i y hy).2, fun z hz => ?_⟩
      linarith [show D i z ≤ D i y from hm hz]
    · exact ⟨1, one_pos, fun y hy => (hK ⟨y, hy⟩).elim⟩
  choose δ hδ hm using margin
  refine ⟨⟨w.order, w.src, w.dst, w.K, w.compact, w.localFinite, w.source,
    fun i y hy => (h i y hy).1, δ, hδ⟩, ?_⟩
  intro u hu i y hy
  refine ⟨(hu i y hy).1, ?_⟩
  rw [← dist_eq_norm]
  apply lt_of_le_of_lt (dist_triangle _
    (jet w.order (Curved.inCharts g (w.src i) (w.dst i)) ((w.src i).val y)) _)
  rw [dist_eq_norm, dist_eq_norm]
  exact (add_lt_add_right (hu i y hy).2 _).trans_le (hm i y hy)

variable [Nonempty M] [T2Space M] [SecondCountableTopology M]

lemma trivial_curved_window (f : CurvedSource n q M N) :
    ∃ w : Curved.Window n q f.val, ∀ g : M → N, Curved.Close w g := by
  obtain ⟨C⟩ := Cover.exists_cover n M
  let dst : ℕ → Chart q N := fun i => ⟨chartAt (R q) (f.val (Classical.arbitrary M)), chart_mem_atlas _ _⟩
  refine ⟨⟨0, C.chart, dst, fun _ => ∅, fun _ => isCompact_empty,
    fun x => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun _ h => by simp at h)⟩,
    fun _ => empty_subset _, fun _ _ h => h.elim, fun _ => 1, fun _ => one_pos⟩,
    fun _ _ _ h => h.elim⟩

/-- The strong Whitney topology on `CurvedSource n q M N` induced by `Curved.Window`. -/
@[instance_reducible] def curvedStrong : TopologicalSpace (CurvedSource n q M N) where
  IsOpen S := ∀ f ∈ S, ∃ w : Curved.Window n q f.val,
    ∀ g : CurvedSource n q M N, Curved.Close w g.val → g ∈ S
  isOpen_univ := fun f _ => by
    obtain ⟨w, hw⟩ := trivial_curved_window f
    exact ⟨w, fun _ _ => mem_univ _⟩
  isOpen_inter := fun S T hS hT f hf => by
    obtain ⟨u, hu⟩ := hS f hf.1
    obtain ⟨v, hv⟩ := hT f hf.2
    obtain ⟨w, hw⟩ := curved_refine_pair u v
    exact ⟨w, fun g hg => ⟨hu g (hw _ hg).1, hv g (hw _ hg).2⟩⟩
  isOpen_sUnion := fun S hS f ⟨T, hT, hf⟩ => by
    obtain ⟨w, hw⟩ := hS T hT f hf
    exact ⟨w, fun g hg => mem_sUnion_of_mem (hw g hg) hT⟩

variable [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]

lemma curved_window_open (f : CurvedSource n q M N) (w : Curved.Window n q f.val) :
    @IsOpen (CurvedSource n q M N) curvedStrong {g | Curved.Close w g.val} := by
  intro g hg
  obtain ⟨v, hv⟩ := curved_recenter (smooth_iff_contMDiff.mpr f.reg)
    (smooth_iff_contMDiff.mpr g.reg) w hg
  exact ⟨v, fun u hu => hv u.val hu⟩

/-- The strong Whitney topology on `CanonTensor n M` induced by `Targets.Window`. -/
@[instance_reducible] def tensorStrong : TopologicalSpace (CanonTensor n M) where
  IsOpen S := ∀ g ∈ S, ∃ w : Targets.Window n M,
    ∀ g' : CanonTensor n M, Targets.Close w g.val g'.val → g' ∈ S
  isOpen_univ := fun _ _ => by
    obtain ⟨C⟩ := Cover.exists_cover n M
    exact ⟨C.window 0 (fun _ => 1) (fun _ => one_pos), fun _ _ => mem_univ _⟩
  isOpen_inter := fun S T hS hT g hg => by
    obtain ⟨u, hu⟩ := hS g hg.1
    obtain ⟨v, hv⟩ := hT g hg.2
    obtain ⟨w, hw⟩ := refine_tensor_window u v
    exact ⟨w, fun g' hg' => ⟨hu g' (hw _ _ hg').1, hv g' (hw _ _ hg').2⟩⟩
  isOpen_sUnion := fun S hS g ⟨T, hT, hg⟩ => by
    obtain ⟨w, hw⟩ := hS T hT g hg
    exact ⟨w, fun g' hg' => mem_sUnion_of_mem (hw g' hg') hT⟩

local instance : TopologicalSpace (CurvedSource n q M N) := curvedStrong
local instance : TopologicalSpace (CanonTensor n M) := tensorStrong

def curvedMapsIn (U : Set (M → N)) : Set (CurvedSource n q M N) := {f | f.val ∈ U}

def Φ_curved {h : Tensors q N} (hh : SmoothTensor h) (f : CurvedSource n q M N) :
    CanonTensor n M :=
  canonT (pullback h f.val) (pullback_smoothTensor hh (smooth_iff_contMDiff.mpr f.reg))

/-- `Curved.Generic n q U` is equivalent to `U` consisting of `ContMDiff` maps and
forming an open dense subset of `CurvedSource n q M N` in the strong Whitney topology. -/
theorem curved_generic_iff {U : Set (M → N)} :
    Curved.Generic n q U ↔
      (∀ f ∈ U, ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ f) ∧
      IsOpen (curvedMapsIn (n := n) (q := q) U) ∧
      Dense (curvedMapsIn (n := n) (q := q) U) := by
  constructor
  · rintro ⟨hsm, hopen, hdense⟩
    refine ⟨fun f hf => smooth_iff_contMDiff.mp (hsm f hf), ?_, ?_⟩
    · intro f hf
      obtain ⟨w, hw⟩ := hopen f.val hf
      exact ⟨w, fun g hg => hw g.val (smooth_iff_contMDiff.mpr g.reg) hg⟩
    · apply dense_iff_inter_open.mpr
      rintro V hV ⟨f, hf⟩
      obtain ⟨w, hw⟩ := hV f hf
      obtain ⟨g, hgU, hgw⟩ := hdense f.val (smooth_iff_contMDiff.mpr f.reg) w
      let g' : CurvedSource n q M N := ⟨g, smooth_iff_contMDiff.mp (hsm g hgU)⟩
      exact ⟨g', hw g' hgw, hgU⟩
  · rintro ⟨hsm, hopen, hdense⟩
    refine ⟨fun f hf => smooth_iff_contMDiff.mpr (hsm f hf), ?_, ?_⟩
    · intro f hf
      obtain ⟨w, hw⟩ := hopen ⟨f, hsm f hf⟩ hf
      exact ⟨w, fun g hg hgw => hw ⟨g, smooth_iff_contMDiff.mp hg⟩ hgw⟩
    · intro f hf w
      let f' : CurvedSource n q M N := ⟨f, smooth_iff_contMDiff.mp hf⟩
      have hv := curved_window_open f' w
      obtain ⟨g, hgw, hgU⟩ := dense_iff_inter_open.mp hdense _ hv ⟨f', curved_close_self w⟩
      exact ⟨g.val, hgU, hgw⟩

/-- `CurvedLocallyOpen n q h U` is equivalent to Mathlib's `IsOpenMap` for the
induced metric operator `f ↦ f^* h` on the subspace `curvedMapsIn U` into `CanonTensor n M`. -/
theorem curved_open_iff {h : Tensors q N} (hh : SmoothTensor h)
    {U : Set (M → N)} (hU : Curved.Generic n q U) :
    CurvedLocallyOpen n q h U ↔
      IsOpenMap (fun f : curvedMapsIn (n := n) (q := q) U => Φ_curved hh f.val) := by
  constructor
  · intro loc S hs
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hs
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨v, hv⟩ := hV f.val hf
    obtain ⟨u, hu⟩ := loc f.val.val f.property v
    refine ⟨u, fun g hg => ?_⟩
    have hc := (closeT_transport (cleanT_on (pullback h f.val.val))
      (show same g.val g.val from fun _ _ _ => rfl) u).mp hg
    obtain ⟨f', hf'U, hf'v, hf'eq⟩ := hu g.val g.reg hc
    let f'' : CurvedSource n q M N := ⟨f', smooth_iff_contMDiff.mp (hU.1 f' hf'U)⟩
    refine ⟨⟨f'', hf'U⟩, hv f'' hf'v, canonT_eq ?_⟩
    exact fun c _ hx => (cleanT_on (pullback h f') c hx).trans (hf'eq c hx)
  · intro ho f hf v
    let f' : CurvedSource n q M N := ⟨f, smooth_iff_contMDiff.mp (hU.1 f hf)⟩
    let V : Set (CurvedSource n q M N) := {g | Curved.Close v g.val}
    have hv : IsOpen V := curved_window_open f' v
    let S := (Subtype.val : curvedMapsIn (n := n) (q := q) U → CurvedSource n q M N) ⁻¹' V
    have hs : IsOpen S := hv.preimage continuous_subtypeVal
    obtain ⟨u, hu⟩ := ho S hs (Φ_curved hh f') ⟨⟨f', hf⟩, curved_close_self v, rfl⟩
    refine ⟨u, fun g hg hc => ?_⟩
    obtain ⟨f'', hf''v, heq⟩ := hu (canonT g hg)
      ((closeT_transport (cleanT_on (pullback h f)) (cleanT_on g) u).mpr hc)
    refine ⟨f''.val.val, f''.property, hf''v, ?_⟩
    intro c x hx
    have hcx := congrArg (fun z : CanonTensor n M => z.val c x) heq
    exact (cleanT_on (pullback h f''.val.val) c hx).symm.trans (hcx.trans (cleanT_on g c hx))

end WhitneyAudit

/-! ### 5. `CurvedMaps` validation against `ContMDiff` and Euclidean `Lifting.Maps` -/

section CurvedMapsAudit

variable {P M N : Type} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (R n) M] [ChartedSpace (R q) N]
  [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]

/-- Every member of a global `CurvedMaps` family is `ContMDiff` in Mathlib. -/
theorem curvedMaps_contMDiff {X : P → M → N} (hX : CurvedMaps n q Set.univ X) (p : P) :
    ContMDiff 𝓘(ℝ, R n) 𝓘(ℝ, R q) ∞ (X p) := by
  apply smooth_iff_contMDiff.mp
  refine ⟨?_, fun c d x hx => ?_⟩
  · have hc : Continuous (fun z : P × M => X z.1 z.2) :=
      continuousOn_univ.mp (by simpa only [Set.univ_prod_univ] using hX.1)
    exact hc.comp (continuous_const.prodMk continuous_id)
  · exact (hX.2 c d p x hx.1 (mem_univ _) hx.2).atPt.contDiffWithinAt

end CurvedMapsAudit

/-! ### 6. Sharpened derivative-loss arithmetic & quantitative pole-order validation -/

section QuantitativeAudit

/-- For every `k` and `m ≥ k + 1`, `sharpLoss k m` strictly improves `Nash.loss m = 29 * m + 89`. -/
theorem sharpLoss_lt_old {k m : ℕ} (hm : k + 1 ≤ m) :
    sharpLoss k m < Nash.loss m := by
  unfold sharpLoss sharpOrder sharpStart sharpDepth sharpPower Nash.loss Nash.order
    Nash.start Nash.depth Nash.power
  omega

/-- `sharpLoss k m` always dominates `m` (and `k + 1`). -/
theorem sharpLoss_ge (k m : ℕ) : m ≤ sharpLoss k m := by
  unfold sharpLoss sharpOrder
  omega

/-- Asymptotic slope `7/3` (vs `29` in `localized.lean`) for `m ≥ 3k + 8`. -/
theorem sharpLoss_asymptotic {k m : ℕ} (hm : 3 * k + 8 ≤ m) :
    3 * sharpLoss k m ≤ 7 * m + 24 * k + 106 := by
  unfold sharpLoss sharpOrder sharpStart sharpDepth sharpPower
  omega

/-- A positive denominator margin `DenomMargin b k L X μ` places every point of `L`
strictly inside `JetRule.domain b k`. -/
theorem denomMargin_in_domain {b : Universal.RingX n q} {k : ℕ} {L : Set (R n)}
    {X : R n → R q} {μ : ℝ} (h : DenomMargin b k L X μ) :
    ∀ x ∈ L, (x, jet k X x) ∈ Targets.domain b k := by
  intro x hx
  have hpos : 0 < |denom b k (jet k X x)| := h.1.trans_le (h.2 x hx)
  exact abs_pos.mp hpos

/-- Sanity check on `poleOrder`: division nesting increments by exactly 1. -/
theorem poleOrder_divide (e : Universal.Expr n q) :
    poleOrder (.divide e) = poleOrder e + 1 := rfl

end QuantitativeAudit

/-! ### 7. Loss-4 coupled proposals (`Five`, `Free5`) and `PlanarDegenerate` validation -/

section Goal3Audit

open Curved.Conormal.Mixed Curved.Conormal.Coupled

/-- `Five` strictly strengthens `Free5` (by setting the 4th-order traceless proposals to 0). -/
theorem five_implies_free5 {K : Type} [Field K] [CharZero K] {U : Data K} {T : Block K} {r : K}
    (h : Five U T r) : Free5 U := by
  intro P₁ P₂ P₃ P₄ P₅
  have ht : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨x₁, x₂, x₃, x₄, x₅, δ, hne, hv, _⟩ := h P₁ P₂ P₃ P₄ P₅ 0 0 0 ht ht ht
  exact ⟨x₁, x₂, x₃, x₄, x₅, δ, hne, hv⟩

/-- `Coupled.Four` implies `Five` (confirming `Five` is a weakening of budget from loss 3 to loss 4). -/
theorem four_implies_five {K : Type} [Field K] [CharZero K] {U : Data K} {T : Block K} {r : K}
    (h : Four U T r) : Five U T r := by
  intro P₁ P₂ _ P₄ P₅ C₁ C₂ _ hC₁ hC₂ _
  obtain ⟨x₁, x₂, x₄, x₅, δ, hne, hv, ht⟩ := h P₁ P₂ P₄ P₅ C₁ C₂ hC₁ hC₂
  refine ⟨x₁, x₂, 0, x₄, x₅, δ, ?_, ?_, fun hr i j => ?_⟩
  · rcases hne with h1 | h2 | h4 | h5
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inr (.inl h4)))
    · exact .inr (.inr (.inr (.inr h5)))
  · simpa only [zero_smul, add_zero] using hv
  · simpa only [zero_smul, add_zero] using ht hr i j

/-- Any `PlanarDegenerate U` forces `Identity U` (`∀ y, test U.2.1 (quadLine U y) = 0`). -/
theorem planarDegenerate_implies_identity {K : Type} [Field K] {U : Data K}
    (h : PlanarDegenerate U) : Identity U := by
  obtain ⟨v, _, horth, htest⟩ := h
  exact fun y => htest (quadLine U y) (horth y)

end Goal3Audit

end CurvedNonlinearAudit
end

#print axioms CurvedNonlinearAudit.smooth_iff_contMDiff
#print axioms CurvedNonlinearAudit.pullback_chart_indep
#print axioms CurvedNonlinearAudit.pullback_bilinear
#print axioms CurvedNonlinearAudit.pullback_mfderiv
#print axioms CurvedNonlinearAudit.pullback_smoothTensor
#print axioms CurvedNonlinearAudit.curved_first_variation
#print axioms CurvedNonlinearAudit.euclidean_recovery
#print axioms CurvedNonlinearAudit.curvedRemainder_zero_deriv
#print axioms CurvedNonlinearAudit.minkowski_pseudoMetric
#print axioms CurvedNonlinearAudit.curved_generic_iff
#print axioms CurvedNonlinearAudit.curved_open_iff
#print axioms CurvedNonlinearAudit.curvedMaps_contMDiff
#print axioms CurvedNonlinearAudit.sharpLoss_lt_old
#print axioms CurvedNonlinearAudit.sharpLoss_ge
#print axioms CurvedNonlinearAudit.sharpLoss_asymptotic
#print axioms CurvedNonlinearAudit.denomMargin_in_domain
#print axioms CurvedNonlinearAudit.poleOrder_divide
#print axioms CurvedNonlinearAudit.five_implies_free5
#print axioms CurvedNonlinearAudit.four_implies_five
#print axioms CurvedNonlinearAudit.planarDegenerate_implies_identity
