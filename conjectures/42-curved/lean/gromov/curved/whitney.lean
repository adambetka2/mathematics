module

public import gromov.curved.self

@[expose] public section

/-! From dense simultaneous parameters to strong Whitney density for an arbitrary open finite-jet relation on coordinate spaces. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

namespace Whitney

open Gromov.Compare Gromov.Jets.RealChart

variable {k : ℕ} {ι : Type} [Fintype ι] {X Z : R n → R q} {Y : ι → R n → R q}
    {O : Set (Tower n k (R q))} {K : Set (R n)}

def Meets (O : Set (Tower n k (R q))) (X : R n → R q) (K : Set (R n)) :=
  ∀ x ∈ K, jet k X x ∈ O

def family (O : Set (Tower n k (R q))) := {X | SmoothMap n X ∧ Meets O X univ}

lemma tolerance (ho : IsOpen O) (hx : SmoothMap n X) (hk : IsCompact K) (h : Meets O X K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : R n → R q, (∀ x ∈ K, ‖jet k X x - jet k Y x‖ < ε) → Meets O Y K := by
  have hc : ContinuousOn (jet k X) K := fun x _ =>
    (jet_smooth (patch_of_map hx (std n) ⟨x,mem_univ _⟩) k).continuousAt.continuousWithinAt
  have hi : jet k X '' K ⊆ O := by rintro _ ⟨x,hx,rfl⟩; exact h x hx
  obtain ⟨ε,hε,he⟩ := (hk.image_of_continuousOn hc).exists_thickening_subset_open ho hi
  refine ⟨ε,hε,fun Y hY x hy => he (Metric.mem_thickening_iff.mpr ⟨_,⟨x,hy,rfl⟩,?_⟩)⟩
  rw [dist_comm,dist_eq_norm]
  exact hY x hy

variable (C : Cover n (R n))

def Stage (C : Cover n (R n)) (O : Set (Tower n k (R q))) (Z : R n → R q)
    (w : Targets.Window n (R n)) (j : ℕ) (X : R n → R q) : Prop :=
  SmoothMap n X ∧ Targets.Close w (localMap Z) (localMap X) ∧ ∀ i < j, Meets O X (C.K i)

lemma compact_step (hy : ∀ i, SmoothMap n (Y i))
    (hd : ∀ X, SmoothMap n X → Dense {u : Params ι | Meets O (adjust X Y u) univ})
    (j : ℕ) :
    ∃ V : ι → R n → R q, (∀ a, SmoothMap n (V a)) ∧ (∀ a, ∀ x ∉ C.L j, V a x = 0) ∧
      ∀ X, SmoothMap n X → Dense {u : Params ι | Meets O (adjust X V u) (C.K j)} := by
  obtain ⟨f,hf,he,hz⟩ := C.cutoff j
  let V := fun i x => f x • Y i x
  refine ⟨V,fun i c => ?_,fun i x h => by simp [V,hz x h],fun X hx => (hd X hx).mono ?_⟩
  · rw [only c]
    exact ((onPatch_iff isOpen_univ _).mp (hf (std n))).smul (hy i (std n))
  intro u hu x hx'
  have eq : adjust X V u =ᶠ[𝓝 x] adjust X Y u := by
    filter_upwards [he x hx'] with y h
    simp [V,adjust,h]
  have heq : jet k (adjust X V u) x = jet k (adjust X Y u) x :=
    jet_germ (c := std n) (mem_univ x) eq k
  rw [heq]
  exact hu x (mem_univ _)

include C in
theorem dense (ho : IsOpen O) (hy : ∀ i, SmoothMap n (Y i))
    (hd : ∀ X, SmoothMap n X → Dense {u : Params ι | Meets O (adjust X Y u) univ})
    (hZ : SmoothMap n Z) (w : Targets.Window n (R n)) :
    ∃ V ∈ family O, Targets.Close w (localMap Z) (localMap V) := by
  let S := fun i => {X // Stage C O Z w i X}
  let first : S 0 := ⟨Z,hZ,fun j _ _ => by simpa using w.pos j,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (s : S i) : ∃ t : S (i+1), EqOn t.val s.val (C.L i)ᶜ := by
    let X := s.val
    have hX : Stage C O Z w i X := s.property
    obtain ⟨V,hV,hs,hh⟩ := compact_step C hy hd i
    have hw := window_control hZ hX.1 hV w hX.2.1 (C.large i) (C.large i).isClosed hs
    have hprev : ∀ᶠ u in 𝓝 (0 : Params ι), ∀ j ∈ Finset.range i, Meets O (adjust X V u) (C.K j) := by
      refine (Finset.eventually_all _).mpr fun j hj => ?_
      obtain ⟨ε,hε,he⟩ := tolerance ho hX.1 (C.compact j) (hX.2.2 _ (Finset.mem_range.mp hj))
      have hc := compact_control hX.1 hX.1 hV (std n) k (ε := ε)
        (C.compact j) (fun _ _ => mem_univ _) (fun _ _ => by simpa using hε)
      exact hc.mono fun _ hu => he _ hu
    obtain ⟨u,hu,hu',hu''⟩ := (hh X hX.1).inter_nhds_nonempty (hw.and hprev)
    refine ⟨⟨adjust X V u,adjust_smooth hX.1 hV u,hu',?_⟩,adjust_out hs u⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact hu'' j (Finset.mem_range.mpr hlt)
    · exact hu
  choose next he using step
  let a : (i : ℕ) → S i := Nat.rec (motive := S) first next
  let X := fun i => (a i).val
  have hs : ∀ i, Stage C O Z w i (X i) := fun i => (a i).property
  obtain ⟨V,hV⟩ := stationary C.localFinite X (fun i => he i (a i))
  refine ⟨V,⟨smooth_stationary hV (fun i => (hs i).1),?_⟩,
    close_stationary hV w (fun i => (hs i).2.1)⟩
  intro x _
  obtain ⟨j,hj⟩ := C.covers x
  obtain ⟨i,hi,e⟩ := ((eventually_gt_atTop j).and
    (jet_stationary hV k (c := std n) (mem_univ x))).exists
  have ee : jet k (X i) x = jet k V x := e
  rw [← ee]
  exact (hs i).2.2 j hi x (interior_subset hj)

theorem generic (ho : IsOpen O) (hy : ∀ i, SmoothMap n (Y i))
    (hd : ∀ X, SmoothMap n X → Dense {u : Params ι | Meets O (adjust X Y u) univ}) :
    Generic n q (family O) := by
  obtain ⟨C⟩ := Cover.exists_cover n (R n)
  refine ⟨fun _ h => smooth_std.mpr h.1,?_,?_⟩
  · intro X hX
    choose ε hp he using fun i => tolerance ho hX.1 (C.compact i)
      (fun x _ => hX.2 x (mem_univ _))
    refine ⟨expand (C.window k ε hp) X,fun V hv h => ⟨smooth_std.mp hv,?_⟩⟩
    intro x _
    obtain ⟨i,hi⟩ := C.covers x
    refine he i V ?_ x (interior_subset hi)
    intro y hy'
    have hh := (h i y hy').2
    change ‖jet k (localMap X (C.chart i)) ((C.chart i).val y) -
      jet k (localMap V (C.chart i)) ((C.chart i).val y)‖ < ε i at hh
    rw [only (C.chart i)] at hh
    exact hh
  intro X hx w
  obtain ⟨V,hV,hc⟩ := dense C ho hy hd (smooth_std.mp hx) (shrink w)
  refine ⟨V,hV,fun i y h => ⟨?_,?_⟩⟩
  · rw [only (w.dst i)]
    exact mem_univ _
  · rw [in_std,in_std]
    exact hc i y h

end Whitney

end Gromov.Curved
end
