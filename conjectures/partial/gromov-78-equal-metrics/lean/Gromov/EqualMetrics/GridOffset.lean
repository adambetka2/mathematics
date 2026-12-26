module

public import Gromov.EqualMetrics.GridHeights
public import Gromov.EqualMetrics.CommonCover

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


namespace Fine

open Gromov.Targets

def travel (hT : q < Fintype.card T) (w : Shift T) : A T :=
  radial hT (depth hT w) w

omit [DecidableEq T] in
lemma travel_continuous {hT : q < Fintype.card T} {w : Shift T} (hw : 0 < depth hT w) :
    ContinuousAt (travel hT) w := by
  let d := depth hT w / 2
  have hd : 0 < d := half_pos hw
  refine (continuous_radial hT hd ((half_lt_self hw).le.trans (depth_le hT w))).continuousAt.congr ?_
  have h := (continuous_depth hT).continuousAt.eventually (lt_mem_nhds (half_lt_self hw))
  filter_upwards [h] with u hu
  have he : d < depth hT u := hu
  simp only [travel,radial,max_eq_right he.le,max_self]

omit [DecidableEq T] in
lemma travel_incidence {hT : q < Fintype.card T} {w : Shift T} (hw : 0 < depth hT w) :
    Incidence q w (travel hT w) :=
  radial_incidence hw le_rfl

structure Offset (H : ℝ) (d w : Shift T) : Prop where
  large : 10 ≤ H
  band : ∀ i, |d i| ≤ H/4
  match_coord : ∀ i, |w i - (H + d i)^2| ≤ 2

variable {H : ℝ} {d w : Shift T} {hT : q < Fintype.card T}

lemma Offset.node_est (h : Offset H d w)
    (hx : travel hT w ∈ C.carrier) (ha : point a ∈ C.carrier) (i : T) :
    |(a i:ℝ) - (H+d i)^2| ≤ 4 := by
  have hv : |travel hT w i - w i| ≤ 1 := snap_close _ _
  have hu : |(a i:ℝ) - travel hT w i| ≤ 1 :=
    Cube.delta ha hx i
  obtain ⟨_,_⟩ := abs_le.mp hv
  obtain ⟨_,_⟩ := abs_le.mp hu
  obtain ⟨_,_⟩ := abs_le.mp (h.match_coord i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Offset.cell (h : Offset H d w) (hT : q < Fintype.card T) :
    RegularBox (face (travel hT w)) (1/H) := by
  have hh (i : T) := h.node_est (on_face (travel hT w)) (low_mem _) i
  have hp := h.large
  exact ⟨fun i => (root_range hp (h.band i) ((hh i).trans (by norm_num))).1,
    by have : 0 < H := by linarith
       positivity,
    (div_le_one (by linarith : 0 < H)).mpr (by linarith),
    fun i => (root_width hp (h.band i) (hh i)).1,fun i => (root_width hp (h.band i) (hh i)).2⟩

lemma Offset.usable (h : Offset H d w) (hw : 0 < depth hT w) :
    Usable q (face (travel hT w)) :=
  ⟨radial_face hw le_rfl,1/H,h.cell hT⟩

lemma Offset.target_bound (h : Offset H d w)
    (hx : travel hT w ∈ C.carrier) (ha : point a ∈ C.carrier) (o : T) (e : Fin q → T) :
    dist (target o e a).ofLp (fun i => factor T q * (d (e i) - d o)) ≤ 16 * factor T q / H := by
  have hd (i : T) := (root_range h.large (h.band i)
    ((h.node_est hx ha i).trans (by norm_num))).2.2.2
  have hp := factor_pos T q
  have hh : 0 < H := lt_of_lt_of_le (by norm_num) h.large
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,target_coordinate,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  obtain ⟨_,_⟩ := abs_le.mp (hd (e i))
  obtain ⟨_,_⟩ := abs_le.mp (hd o)
  rw [show 16 * factor T q / H = factor T q * (8/H+8/H) by ring]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le

def Folded (o : T) (e : Fin q → T) (f : A T → A (Fin q)) :=
  ∀ C, Usable q C → Tiled f (box C) ∧ ∀ a, point a ∈ C.carrier → f (node a) = target o e a

lemma folded_exists (hT : q < Fintype.card T) (o : T) (e : Fin q → T) :
    ∃ f, Folded o e f :=
  scheduled_global o hT.le (target o e) (fun h => target_close o e h)

lemma Offset.error (h : Offset H d w) (hw : 0 < depth hT w)
    {o : T} {e : Fin q → T} {f : A T → A (Fin q)}
    (hf : Folded o e f) {g : R q}
    (hg : dist g (f (warp (travel hT w))).ofLp ≤ (1/H) * diameter T) :
    dist g (fun i => factor T q * (d (e i) - d o)) ≤ radius T q / H := by
  let C := face (travel hT w)
  have hc : RegularBox C (1/H) := h.cell hT
  have hx : travel hT w ∈ C.carrier := on_face _
  have hx' : warp (travel hT w) ∈ box C := mem_image_of_mem _ hx
  have ha : node C.low ∈ box C := mem_image_of_mem _ (low_mem _)
  obtain ⟨ht,hv⟩ := hf _ (h.usable hw)
  have hs := (ht.short (box_convex C) hx' ha).trans (box_bound hc hx' ha)
  rw [hv _ (low_mem _)] at hs
  have hd := view_dist hs
  rw [← dist_eq_norm] at hd
  refine (dist_triangle _ _ _).trans (add_le_add hg ((dist_triangle _ _ _).trans
    (add_le_add hd (h.target_bound hx (low_mem _) o e)))) |>.trans_eq ?_
  unfold radius
  ring

end Fine

end Gromov.EqualMetrics.Folding
end
