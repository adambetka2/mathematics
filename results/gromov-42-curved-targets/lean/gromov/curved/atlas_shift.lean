module

public import gromov.curved.atlas_motion

@[expose] public section

/-! A finite-dimensional perturbation in one target chart with compact support in the source. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

open Gromov.Jets.RealChart
variable {ι : Type} [Fintype ι] {Y : ι → M → R q} {L : Set M} {u : Params ι}

open Classical in
def shift (d : Chart q N) (g : M → N) (Y : ι → M → R q) (u : Params ι) (x : M) : N :=
  if g x ∈ d.val.source then d.val.symm (adjust (d.val ∘ g) Y u x) else g x

def Valid (d : Chart q N) (g : M → N) (Y : ι → M → R q) (u : Params ι) (L : Set M) :=
  MapsTo (adjust (d.val ∘ g) Y u) L d.val.target

structure ShiftData (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (d : Chart q N) (g : M → N) (Y : ι → M → R q) (L : Set M) : Prop where
  smooth : Smooth n q g
  regular : ∀ i, SmoothMap n (Y i)
  large : IsCompact L
  target : MapsTo g L d.val.source
  supp : ∀ i, ∀ x ∉ L, Y i x = 0

omit [TopologicalSpace M] in
@[simp] lemma shift_zero (d : Chart q N) (g : M → N) (Y : ι → M → R q) :
    shift d g Y 0 = g := by
  funext y
  unfold shift
  split
  · next hy => rw [adjust_zero,Function.comp_apply,d.val.left_inv hy]
  · rfl

namespace ShiftData
variable (H : ShiftData n d g Y L)
include H

lemma out (u : Params ι) : EqOn (shift d g Y u) g Lᶜ := by
  intro y hy
  unfold shift
  split
  · next ht =>
      rw [adjust_out H.supp u hy,Function.comp_apply,d.val.left_inv ht]
  · rfl

lemma valid_at (hu : Valid d g Y u L) (hx : g x ∈ d.val.source) :
    adjust (d.val ∘ g) Y u x ∈ d.val.target := by
  by_cases h : x ∈ L
  · exact hu h
  · rw [adjust_out H.supp u h]
    exact d.val.map_source hx

lemma joint (hx : g x ∈ d.val.source) :
    ContinuousAt (fun z : Params ι × M => adjust (d.val ∘ g) Y z.1 z.2) (u,x) := by
  have hc : ContinuousAt (d.val ∘ g) x := (d.val.continuousAt hx).comp H.smooth.1.continuousAt
  have hy (i) := (smooth_std.mpr (H.regular i)).1
  have hs : Continuous (fun z : Params ι × M => ∑ i, z.1 i • Y i z.2) := by fun_prop
  exact (hc.comp (f := Prod.snd) (x := (u,x)) continuousAt_snd).add hs.continuousAt

lemma small : ∀ᶠ u in 𝓝 0, Valid d g Y u L := by
  have h : ∀ᶠ u in 𝓝 0, ∀ x ∈ L, adjust (d.val ∘ g) Y u x ∈ d.val.target := by
    refine H.large.eventually_forall_of_forall_eventually fun x hx => ?_
    exact (H.joint (u := 0) (H.target hx)).eventually (d.val.open_target.eventually_mem
      (by simpa using d.val.map_source (H.target hx)))
  exact h.mono fun _ hu _ hx => hu _ hx

variable [T2Space M]

lemma joint_shift (hu : Valid d g Y u L) (y : M) :
    ContinuousAt (Function.uncurry (shift d g Y)) (u,y) := by
  by_cases h : g y ∈ d.val.source
  · have hh := (d.val.symm.continuousAt (H.valid_at hu h)).comp
      (f := fun z : Params ι × M => adjust (d.val ∘ g) Y z.1 z.2)
      (x := (u,y)) (H.joint h)
    apply hh.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((H.smooth.1.isOpen_preimage _ d.val.open_source).mem_nhds h)] with z hz
    exact ite_eq_left (show g z.2 ∈ d.val.source from hz)
  · have hy : y ∉ L := fun e => h (H.target e)
    refine (H.smooth.1.continuousAt.comp (x := (u,y)) (f := Prod.snd)
      continuousAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (H.large.isClosed.isOpen_compl.mem_nhds hy)]
      with z hz
    exact H.out _ hz

variable [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma joint_regular (hu : Valid d g Y u L) (c : Chart n M) (e : Chart q N) {y : R n}
    (hy : y ∈ domain (shift d g Y u) c e) :
    ContDiffAt ℝ ∞ (fun z : Params ι × R n => inCharts (shift d g Y z.1) c e z.2) (u,y) := by
  by_cases h : g (c.val.symm y) ∈ d.val.source
  · let W (z : Params ι × R n) := adjust (d.val ∘ g) Y z.1 (c.val.symm z.2)
    have hw : ContDiffAt ℝ ∞ W (u,y) := by
      have hh := (H.smooth.2 c d).contDiffAt ((dom_open H.smooth c d).mem_nhds ⟨hy.1,h⟩)
      change ContDiffAt ℝ ∞ (fun z : Params ι × R n => inCharts g c d z.2 +
        ∑ i, z.1 i • localMap (Y i) c z.2) _
      exact (hh.comp (f := Prod.snd) (u,y) contDiffAt_snd).add (ContDiffAt.sum fun i _ =>
        ((contDiffAt_apply ℝ (fun _ : ι => ℝ) i u).comp (f := Prod.fst) (u,y) contDiffAt_fst).fun_smul
          ((patch_of_map (H.regular i) c ⟨_,hy.1⟩).comp (f := Prod.snd) (u,y) contDiffAt_snd))
    have ho : W (u,y) ∈ overlap d e := by
      refine ⟨H.valid_at hu h,?_⟩
      have he : shift d g Y u (c.val.symm y) ∈ e.val.source := hy.2
      rw [shift,ite_eq_left h] at he
      exact he
    refine ((change_smooth ho).comp (f := W) _ hw).congr_of_eventuallyEq ?_
    have hcont := H.smooth.1.continuousAt.comp (f := c.val.symm) (c.val.symm.continuousAt hy.1)
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hcont.preimage_mem_nhds
      (d.val.open_source.mem_nhds h))] with z hz
    have hz' : g (c.val.symm z.2) ∈ d.val.source := hz
    simp only [inCharts,Function.comp_apply,shift,ite_eq_left hz']
    rfl
  · have hm : c.val.symm y ∉ L := fun h' => h (H.target h')
    have he : y ∈ domain g c e :=
      ⟨hy.1,show g (c.val.symm y) ∈ e.val.source by rw [← H.out u hm]; exact hy.2⟩
    have hd := (H.smooth.2 c e).contDiffAt ((dom_open H.smooth c e).mem_nhds he)
    refine (hd.comp (f := Prod.snd) (u,y) contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((c.val.symm.continuousAt hy.1).preimage_mem_nhds (H.large.isClosed.isOpen_compl.mem_nhds hm))]
      with z hz
    exact congrArg e.val (H.out z.1 hz)

theorem motion : Motion n q g (shift d g Y) L := by
  have hv : Valid d g Y 0 L := H.small.self_of_nhds
  refine ⟨shift_zero _ _ _,H.out,H.joint_shift hv,fun c e y hy => H.joint_regular hv c e ?_⟩
  rwa [shift_zero]

lemma smooth_shift (hu : Valid d g Y u L) : Smooth n q (shift d g Y u) := by
  constructor
  · exact continuous_iff_continuousAt.mpr fun y =>
      (H.joint_shift hu y).comp (f := fun x => (u,x)) (x := y)
        (continuousAt_const.prodMk continuousAt_id)
  · intro c e y hy
    exact ((H.joint_regular hu c e hy).comp (f := fun x => (u,x)) y
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

end ShiftData

end Gromov.Curved.Atlas
end
