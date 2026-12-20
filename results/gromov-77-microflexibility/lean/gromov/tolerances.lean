module

public import gromov.spread

@[expose] public section

/-! Compactness turns pointwise continuity of jet variations into a
strict tolerance on a whole compact part of a Whitney window. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Jets.RealChart

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {ι : Type} [Fintype ι] {X Z : M → R q} {Y : ι → M → R q}

lemma jet_adjust (hX : SmoothMap n X) (hY : ∀ i, SmoothMap n (Y i))
    (c : Chart n M) (k : ℕ) {x : R n} (hx : x ∈ c.val.target) (u : Params ι) :
    jet k (localMap (adjust X Y u) c) x =
      jet k (localMap X c) x + ∑ i, u i • jet k (localMap (Y i) c) x := by
  have he : localMap (adjust X Y u) c = localMap X c + ∑ i, u i • localMap (Y i) c := by
    funext w
    simp [localMap,adjust,Finset.sum_apply]
  have hc (i : ι) : ContDiffAt ℝ ∞ (localMap (Y i) c) x := patch_of_map (hY i) c ⟨x,hx⟩
  let f := fun i => u i • localMap (Y i) c
  have hf (i : ι) : ContDiffAt ℝ ∞ (f i) x := (hc i).const_smul (u i)
  have hs : ContDiffAt ℝ ∞ (∑ i, f i) x := by
    rw [show (∑ i, f i) = (fun w => ∑ i, f i w) from funext (fun _ => Finset.sum_apply _ _ _)]
    exact ContDiffAt.sum fun i _ => hf i
  rw [he]
  funext j
  simp only [jet,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  rw [iteratedFDeriv_add_apply ((patch_of_map hX c ⟨x,hx⟩).of_le (by simp))
    (hs.of_le (by simp)),iteratedFDeriv_sum_apply (fun i _ => (hf i).of_le (by simp))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    iteratedFDeriv_const_smul_apply ((hc i).of_le (by simp)))

lemma jet_joint (hX : SmoothMap n X) (hY : ∀ i, SmoothMap n (Y i))
    (c : Chart n M) (k : ℕ) {x : R n} (hx : x ∈ c.val.target) :
    ContinuousAt (fun z : Params ι × R n => jet k (localMap (adjust X Y z.1) c) z.2)
      (0,x) := by
  have hu {V : M → R q} (hV : SmoothMap n V) :
      ContDiffAt ℝ ∞ (fun z : Params ι × R n => jet k (localMap V c) z.2) (0,x) :=
    (jet_smooth (patch_of_map hV c ⟨x,hx⟩) k).comp
      (f := Prod.snd) ((0:Params ι),x) contDiffAt_snd
  have ha (i : ι) : ContDiffAt ℝ ∞ (fun z : Params ι × R n => z.1 i) (0,x) :=
    (contDiffAt_apply ℝ (fun _ => ℝ) i (0:Params ι)).comp (f := Prod.fst) ((0:Params ι),x) contDiffAt_fst
  have hh : ContDiffAt ℝ ∞ (fun z : Params ι × R n => jet k (localMap X c) z.2 +
      ∑ i, z.1 i • jet k (localMap (Y i) c) z.2) (0,x) :=
    (hu hX).add (ContDiffAt.sum fun i _ => (ha i).fun_smul (hu (hY i)))
  apply hh.continuousAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (c.val.open_target.mem_nhds hx)] with z hz
  exact jet_adjust hX hY c k hz z.1

lemma compact_control (hZ : SmoothMap n Z) (hX : SmoothMap n X)
    (hY : ∀ i, SmoothMap n (Y i)) (c : Chart n M) (k : ℕ) {ε : ℝ}
    {K : Set (R n)} (hK : IsCompact K) (hi : K ⊆ c.val.target)
    (h : ∀ x ∈ K, ‖jet k (localMap Z c) x - jet k (localMap X c) x‖ < ε) :
    ∀ᶠ u in 𝓝 (0 : Params ι), ∀ x ∈ K,
      ‖jet k (localMap Z c) x - jet k (localMap (adjust X Y u) c) x‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  have hd : ContinuousAt (fun z : Params ι × R n => jet k (localMap Z c) z.2) (0,x) :=
    (jet_smooth (patch_of_map hZ c ⟨x,hi hx⟩) k).continuousAt.comp
      (f := Prod.snd) (g := jet k (localMap Z c)) (x := ((0:Params ι),x)) continuousAt_snd
  exact (hd.sub (jet_joint hX hY c k (hi hx))).norm.eventually
    (gt_mem_nhds (by simpa using h x hx))

lemma jet_germ {c : Chart n M} {p : M} (hp : p ∈ c.val.source) (he : X =ᶠ[𝓝 p] Z)
    (k : ℕ) : jet k (localMap X c) (c.val p) = jet k (localMap Z c) (c.val p) :=
  funext fun j => ((he.comp_tendsto (c.val.tendsto_symm hp)).iteratedFDeriv ℝ j.val).eq_of_nhds

theorem window_control (hZ : SmoothMap n Z) (hX : SmoothMap n X)
    (hY : ∀ i, SmoothMap n (Y i)) (w : Window n M)
    (hw : Close w (localMap Z) (localMap X)) {L : Set M} (hL : IsCompact L)
    (hcl : IsClosed L) (hs : ∀ i, ∀ x ∉ L, Y i x = 0) :
    ∀ᶠ u in 𝓝 (0 : Params ι), Close w (localMap Z) (localMap (adjust X Y u)) := by
  let B := {j | (w.K j ∩ L).Nonempty}
  have hb : B.Finite := w.localFinite.finite_nonempty_inter_compact hL
  let S := fun j => (w.chart j).val '' w.K j
  let P := fun j (u : Params ι) => ∀ x ∈ S j,
    ‖jet w.order (localMap Z (w.chart j)) x -
      jet w.order (localMap (adjust X Y u) (w.chart j)) x‖ < w.eps j
  have he : ∀ᶠ u in 𝓝 (0 : Params ι), ∀ j ∈ B, P j u := by
    refine (eventually_all_finite hb).mpr fun j _ =>
      compact_control hZ hX hY _ _
        ((w.compact j).image_of_continuousOn ((w.chart j).val.continuousOn.mono (w.inside j)))
        ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩
      exact (w.chart j).val.map_source (w.inside j hp)
    · rintro _ ⟨p,hp,rfl⟩
      exact hw j p hp
  filter_upwards [he] with u hu
  intro j p hp
  by_cases hj : j ∈ B
  · exact hu j hj _ ⟨p,hp,rfl⟩
  have hn : p ∉ L := fun h => hj ⟨p,hp,h⟩
  have hv : adjust X Y u =ᶠ[𝓝 p] X := (adjust_out hs u).eventuallyEq_of_mem
    (hcl.isOpen_compl.mem_nhds hn)
  rw [jet_germ (w.inside j hp) hv]
  exact hw j p hp

end Gromov.Targets
end
