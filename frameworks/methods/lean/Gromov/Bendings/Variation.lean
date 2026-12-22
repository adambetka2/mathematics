module

public import Gromov.Curved.AtlasRebase

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Ambient
open scoped ContDiff Manifold
open Filter Topology Set Targets Curved Curved.Atlas

variable {n q : ℕ}

lemma contract_smooth {m : R n → Mat q} {u v : R n → R q} {x : R n}
    (hm : ContDiffAt ℝ ∞ m x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => contract (m z) (u z) (v z)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j).mul (contDiffAt_pi.mp hu i)).mul
      (contDiffAt_pi.mp hv j)

lemma change_smooth_at {m : R q → Mat q} {X V : R n → R q} {x : R n}
    (hm : ContDiffAt ℝ ∞ m (X x)) (hx : ContDiffAt ℝ ∞ X x) (hv : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (change m X V) x := by
  have hd (i : Fin n) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ X z (basisVector i)) x :=
    (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have he (i : Fin n) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ V z (basisVector i)) x :=
    (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hh := hm.comp (f := X) x hx
  have dh := ((hm.fderiv_right (m := ∞) (by simp)).comp (f := X) x hx).clm_apply hv
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact ((contract_smooth dh (hd i) (hd j)).add
    (contract_smooth hh (he i) (hd j))).add (contract_smooth hh (hd i) (he j))

lemma change_symm {m : R q → Mat q} {X V : R n → R q} {x : R n}
    (hm : DifferentiableAt ℝ m (X x)) (hx : DifferentiableAt ℝ X x)
    (hv : DifferentiableAt ℝ V x) (hs : ∀ᶠ z in 𝓝 (X x), ∀ i j, m z i j = m z j i)
    (i j : Fin n) : change m X V x i j = change m X V x j i := by
  have hc : ContinuousAt (fun t : ℝ => (X + t • V) x) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have ht' : Tendsto (fun t : ℝ => (X + t • V) x) (𝓝 0) (𝓝 (X x)) := by
    simpa only [zero_smul,add_zero] using hc.tendsto
  have ht := ht'.eventually hs
  refine (first_variation hm hx hv i j).unique
    ((first_variation hm hx hv j i).congr_of_eventuallyEq ?_)
  filter_upwards [ht] with t h
  exact contract_comm h _ _

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] {f : M → N}
    {h : Tensors q N} {V : Chart q N → M → R q}
    {c a : Chart n M} {d e : Chart q N} {x : R n}

def strain (h : Tensors q N) (f : M → N) (V : Chart q N → M → R q) : Tensors n M :=
  fun c x =>
    let d := centerChart q (f (c.val.symm x))
    change (h d) (inCharts f c d) (V d ∘ c.val.symm) x

lemma regular (hf : Curved.Smooth n q f) (hv : Along f V n) (hx : x ∈ Curved.domain f c d) :
    ContDiffAt ℝ ∞ (V d ∘ c.val.symm) x :=
  (hv.1 c d).contDiffAt ((dom_open hf c d).mem_nhds hx)

variable [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma independent (hh : SmoothTensor h) (hf : Curved.Smooth n q f) (hv : Along f V n)
    (hx : x ∈ Curved.domain f c d) (he : x ∈ Curved.domain f c e) :
    change (h e) (inCharts f c e) (V e ∘ c.val.symm) x =
    change (h d) (inCharts f c d) (V d ∘ c.val.symm) x := by
  have hm : inCharts f c e =ᶠ[𝓝 x] changeCoord d e ∘ inCharts f c d := by
    filter_upwards [(dom_open hf c d).eventually_mem hx] with y hy
    exact congrArg e.val (d.val.left_inv hy.2).symm
  have hp : V e ∘ c.val.symm =ᶠ[𝓝 x]
      push (changeCoord d e) (inCharts f c d) (V d ∘ c.val.symm) := by
    filter_upwards [(dom_open hf c d).eventually_mem hx,
      (dom_open hf c e).eventually_mem he] with y hy hy'
    exact hv.2 d e _ hy.2 hy'.2
  rw [germ hm hp]
  exact target hh (to_target hx he.2) ((reg hf hx).atPt.differentiableAt (by simp))
    ((regular hf hv hx).differentiableAt (by simp))

theorem strain_eq (hh : SmoothTensor h) (hf : Curved.Smooth n q f) (hv : Along f V n)
    (hx : x ∈ Curved.domain f c d) :
    strain h f V c x = change (h d) (inCharts f c d) (V d ∘ c.val.symm) x :=
  independent hh hf hv hx (e := centerChart q (f (c.val.symm x)))
    ⟨hx.1,mem_chart_source (R q) _⟩

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem strain_tensor (hh : SmoothTensor h) (hf : Curved.Smooth n q f) (hv : Along f V n) :
    SmoothTensor (strain (n := n) h f V) := by
  refine ⟨?_,?_,?_⟩
  · intro c x hx
    let d := centerChart q (f (c.val.symm x))
    have hu : x ∈ Curved.domain f c d := ⟨hx,mem_chart_source (R q) _⟩
    have hm := (reg_tensor (c := d) hh (d.val.map_source hu.2)).atPt
    have hs := change_smooth_at (X := inCharts f c d) hm (reg hf hu).atPt (regular hf hv hu)
    exact (hs.congr_of_eventuallyEq (((dom_open hf c d).eventually_mem hu).mono
      fun _ hy => strain_eq hh hf hv hy)).contDiffWithinAt
  · intro c x hx i j
    let d := centerChart q (f (c.val.symm x))
    have hu : x ∈ Curved.domain f c d := ⟨hx,mem_chart_source (R q) _⟩
    have hz : inCharts f c d x ∈ d.val.target := d.val.map_source hu.2
    rw [strain_eq hh hf hv hu]
    exact change_symm ((reg_tensor hh hz).atPt.differentiableAt (by simp))
      ((reg hf hu).atPt.differentiableAt (by simp)) ((regular hf hv hu).differentiableAt (by simp))
      ((d.val.open_target.eventually_mem hz).mono (hh.2.1 d)) i j
  intro c a x hx ha i j
  let d := centerChart q (f (c.val.symm x))
  have hu : x ∈ Curved.domain f c d := ⟨hx,mem_chart_source (R q) _⟩
  have ht : x ∈ overlap c a := ⟨hx,ha⟩
  have hw : changeCoord c a x ∈ Curved.domain f a d := at_dom ha hu.2
  have hm : inCharts f c d =ᶠ[𝓝 x] inCharts f a d ∘ changeCoord c a :=
    map_change ht (d.val ∘ f)
  have he : V d ∘ c.val.symm =ᶠ[𝓝 x] (V d ∘ a.val.symm) ∘ changeCoord c a :=
    map_change ht (V d)
  rw [strain_eq hh hf hv hu,germ hm he]
  have hw' : a.val (c.val.symm x) ∈ Curved.domain f a d := hw
  simp only [strain_eq hh hf hv hw']
  exact source (φ := changeCoord c a) ((change_smooth ht).differentiableAt (by simp))
    ((reg hf hw).atPt.differentiableAt (by simp)) ((regular hf hv hw).differentiableAt (by simp)) i j

end Gromov.Bendings.Ambient
end
