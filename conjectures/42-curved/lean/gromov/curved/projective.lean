module

public import gromov.curved.self
public import gromov.curved.gauge
public import gromov.curved.jet

@[expose] public section

/-! Generic simultaneous metric inversion for the projective class on the whole coordinate space. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {f V : M → R q} {U : Set (M → R q)} {h : Tensors q (R q)} {g : Tensors n M}

open Gromov.Compare Gromov.Patching

theorem transfer (hh : PseudoMetric h) (A : Gauge (h (std q))) (hu : GoodSet n U)
    (hi : Infinitesimal n U) : Inverts n h U := by
  obtain ⟨a,b,Ω,r,hr,hΩ,H⟩ := hi
  let m := max a b
  let pa : Inputs n q m →L[ℝ] Inputs n q a :=
    (ContinuousLinearMap.id ℝ _).prodMap (truncateTower (le_max_left _ _))
  let pb : Inputs n q m →L[ℝ] Tower n b (R q) :=
    (truncateTower (le_max_right a b)).comp (ContinuousLinearMap.snd ℝ _ _)
  let px : Inputs n q m →L[ℝ] R q :=
    (value n m (R q)).comp (ContinuousLinearMap.snd ℝ _ _)
  have he (f : R n → R q) (x : R n) : px (x,jet m f x) = f x := value_jet f x m
  let α : R q → ℝ := fun y => (A.ρ y)⁻¹
  have ha : ContDiff ℝ ∞ α := A.scale.inv A.nonzero
  obtain ⟨B,hB,hJ⟩ := multiply_jet n b (Mat n) ha
  let R₀ : Chart n M → Rule n q m b := fun c z =>
    (A.T (px z)).comp ((r c (pa z)).comp (B (pb z)))
  refine ⟨m,b,fun c _ => pa ⁻¹' Ω c,fun c _ => R₀ c,?_,?_,?_⟩
  · intro c d
    have hc := (hr c).2.comp (s := pa ⁻¹' Ω c) pa.contDiff.contDiffOn (fun _ hz => hz)
    exact ⟨(hr c).1.preimage pa.continuous,
      (A.regular.comp px.contDiff).contDiffOn.clm_comp
        (hc.clm_comp (hB.comp pb.contDiff).contDiffOn)⟩
  · intro f hf c d x hx
    rw [in_std]
    exact hΩ f hf c x hx.1
  intro f hf g hg
  have hs := (hu.1 f hf).1
  let l : Tensors n M := fun c y => α (localMap f c y) • g c y
  have hl : SmoothTensor l := tensor_scale (a := α ∘ f)
    (fun c => ha.comp_contDiffOn (hs c)) hg
  obtain ⟨W,hw,hinv,hrule⟩ := H f hf l hl
  let V := fun y => A.T (f y) (W y)
  have hv : SmoothMap n V := fun c =>
    (A.regular.comp_contDiffOn (hs c)).clm_apply (hw c)
  refine ⟨fun _ => V,along_std f hv,?_⟩
  intro c d x hx
  have hy := hx.1
  rw [only d,in_std]
  have hx' := reg_map hs hy
  have hw' := reg_map hw hy
  constructor
  · funext i j
    have ht : localMap f c x ∈ (std q).val.target := mem_univ _
    have hr' := reg_tensor hh.1 ht
    change change (h (std q)) (localMap f c) (A.apply (localMap f c) (localMap W c)) x i j = _
    rw [A.identity (hr'.atPt.differentiableAt (by simp)) (hx'.atPt.differentiableAt (by simp))
      (hw'.atPt.differentiableAt (by simp)) (hh.1.2.1 (std q) _ ht)]
    change A.ρ (localMap f c x) * linearized f W c x i j = _
    rw [hinv c hy]
    exact mul_inv_cancel_left₀ (A.nonzero _) _
  · have hb : B (pb (x,jet m (localMap f c) x)) (jet b (g c) x) = jet b (l c) x :=
      hJ hx' (reg_tensor hg hy)
    simp only [R₀,ContinuousLinearMap.comp_apply,he,hb]
    change A.T (localMap f c x) (localMap W c x) = _
    rw [hrule c x hy]
    rfl

theorem projective (hn : 0 < n) (hq : slots n < q)
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hh : PseudoMetric h) (A : Gauge (h (std q))) :
    ∃ U : Set (M → R q), Generic n q U ∧ Inverts n h U := by
  obtain ⟨U,hu,hi,_⟩ := joint n q hn hq M
  exact ⟨U,generic_std hu,transfer hh A hu hi⟩

end Gromov.Curved
end
