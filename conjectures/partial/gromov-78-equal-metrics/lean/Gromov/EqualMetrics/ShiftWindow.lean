module

public import Gromov.EqualMetrics.GridDepth

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Metric
variable {T M : Type} [Fintype T] {h : M → Shift T}

lemma shift_window (hq : q < Fintype.card T) (hn : n ≤ q) (hc : IsCompact (range h))
    {b : Shift T} (hb : ‖b‖ < 1) (hg : GoodShift n h b) :
    ∃ (W : Set (Shift T)) (V : Set (Shift T)) (d : ℝ), IsCompact W ∧ IsOpen V ∧ b ∈ V ∧
      0 < d ∧ d ≤ 1/2 ∧ (∀ w ∈ W, d ≤ depth hq w) ∧
      ∀ a ∈ V, ‖a‖ < 1 ∧ ∀ x, h x + a ∈ W := by
  let L (w : Shift T × Shift T) := w.1+w.2
  have hl : Continuous L := continuous_fst.add continuous_snd
  let U := {w : Shift T × Shift T | 0 < depth hq (L w)}
  have ho : IsOpen U := isOpen_lt continuous_const ((continuous_depth hq).comp hl)
  have he : range h ×ˢ {b} ⊆ U := by
    rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,hb⟩
    change _ = b at hb
    subst_vars
    refine depth_pos hq fun e => ?_
    have hi : n+1 ≤ q+1 := Nat.succ_le_succ hn
    obtain ⟨i,hi'⟩ := hg x ((⟨Fin.castLE hi,Fin.castLE_injective hi⟩ : Fin (n+1) ↪ Fin (q+1)).trans e)
    exact ⟨Fin.castLE hi i,hi'⟩
  obtain ⟨A,B,_,hB,hA,hb',hs⟩ := generalized_tube_lemma hc isCompact_singleton ho he
  have hmem : B ∩ ball (0:Shift T) 1 ∈ 𝓝 b :=
    inter_mem (hB.mem_nhds (hb' (mem_singleton _))) (isOpen_ball.mem_nhds (by simpa using hb))
  obtain ⟨r,hr,hbr⟩ := nhds_basis_closedBall.mem_iff.mp hmem
  let W := L '' (range h ×ˢ closedBall b r)
  have hW : IsCompact W := (hc.prod (isCompact_closedBall _ _)).image hl
  have hp : ∀ w ∈ W, 0 < depth hq w := by
    rintro _ ⟨z,⟨ha,hb⟩,rfl⟩
    exact hs ⟨hA ha,(hbr hb).1⟩
  obtain ⟨d,hd,hd'⟩ := hW.exists_forall_le' (continuous_depth hq).continuousOn hp
  refine ⟨W,ball b r,min d (1/2),hW,isOpen_ball,mem_ball_self hr,lt_min hd (by norm_num),
    min_le_right _ _,fun w hw => (min_le_left _ _).trans (hd' w hw),?_⟩
  intro a ha
  have he := ball_subset_closedBall ha
  exact ⟨by simpa using (hbr he).2,fun x => ⟨(h x,a),⟨mem_range_self _,he⟩,rfl⟩⟩

variable [DecidableEq T]

lemma radial_window (hq : q < Fintype.card T) (hn : n ≤ q) (hc : IsCompact (range h))
    {b : Shift T} (hb : ‖b‖ < 1) (hg : GoodShift n h b) :
    ∃ (W V : Set (Shift T)) (P : Set (Cube T)) (Z : Shift T → A T),
      IsCompact W ∧ IsOpen V ∧ b ∈ V ∧ P.Finite ∧ (∀ C ∈ P, C.axes.card ≤ q) ∧ Continuous Z ∧
      (∀ w ∈ W, Z w ∈ mesh P ∧ Incidence q w (Z w) ∧ ∀ i, |Z w i - w i| ≤ 1) ∧
      ∀ a ∈ V, ‖a‖ < 1 ∧ ∀ x, h x + a ∈ W := by
  obtain ⟨W,V,d,hW,hV,hb,hd,hd',hw,ha⟩ := shift_window hq hn hc hb hg
  have hr := continuous_radial hq hd hd'
  let P := face '' (radial hq d '' W)
  refine ⟨W,V,P,radial hq d,hW,hV,hb,finite_faces (hW.image hr),?_,hr,?_,ha⟩
  · rintro _ ⟨_,⟨w,hw',rfl⟩,rfl⟩
    exact radial_face hd (hw w hw')
  · intro w hw'
    exact ⟨mem_biUnion (mem_image_of_mem face (mem_image_of_mem _ hw')) (on_face _),
      radial_incidence hd (hw w hw'),fun i => snap_close _ _⟩

end Gromov.EqualMetrics.Folding
end
