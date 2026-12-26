module

public import Gromov.EqualMetrics.GridBoxes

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

def allowance (T : Type) [Fintype T] : ℝ := (400 * diameter T)⁻¹

lemma allowance_pos (T : Type) [Fintype T] : 0 < allowance T :=
  inv_pos.mpr (mul_pos (by norm_num) (diameter_pos _))

variable {l : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g : A T → F} {b : F}

omit [DecidableEq T] in
lemma spare {d r : ℝ} (hl : 0 < l) (hd : d ≤ l * diameter T)
    (hr : r ≤ l * diameter T) (hd0 : 0 ≤ d) (hr0 : 0 ≤ r)
    (he : l ^ 2 ≤ 100 * (d ^ 2 - r ^ 2)) : 2 * allowance T * l ≤ d - r := by
  have hh : 0 ≤ d - r := sub_nonneg.mpr (by nlinarith)
  have he' : l ^ 2 ≤ 200 * (l * diameter T) * (d - r) := by
    nlinarith [mul_le_mul_of_nonneg_right (show d+r ≤ 2*(l*diameter T) by linarith) hh]
  have hs : l ≤ 200 * diameter T * (d - r) :=
    (mul_le_mul_iff_right₀ hl).mp (by nlinarith)
  rw [allowance,mul_comm (2:ℝ), mul_assoc,inv_mul_le_iff₀ (mul_pos (by norm_num) (diameter_pos _))]
  linarith

omit [InnerProductSpace ℝ F] in
lemma protect (hC : RegularBox C l) (ha : point a ∈ C.carrier) (ht : Tiled f (box C))
    (hb : ∀ c, point c ∈ C.carrier → dist b (f (node c)) ≤ 2 * allowance T * l) :
    Guard f (box C) (node a) b (openStar a) := by
  intro x hx hout
  obtain ⟨c,hc,he⟩ := box_neighbor hC ha hx hout
  have hav : node a ∈ box C := mem_image_of_mem _ ha
  have hcv : node c ∈ box C := mem_image_of_mem _ hc
  have hd := spare hC.pos (box_bound hC hav hx) (box_bound hC hcv hx) dist_nonneg dist_nonneg he
  exact (dist_triangle b (f (node c)) (f x)).trans
    ((add_le_add (hb c hc) (ht.short (box_convex C) hcv hx)).trans (by linarith))

def push (f : A T → F) (a : Node T) (b : F) := adjust f (node a) b (openStar a)

lemma outside (hC : upright C) (ha : point a ∉ C.carrier) :
    EqOn (push f a b) f (box C) := by
  rintro _ ⟨x,hx,rfl⟩
  apply adjust_out
  rw [openStar,mem_preimage,read_warp hC hx]
  exact fun hs => ha (Cube.vertex hx hs)

lemma push_node (hC : upright C) (hc : point c ∈ C.carrier) :
    push f a b (node c) = if c = a then b else f (node c) := by
  by_cases he : c = a
  · subst c
    rw [ite_eq_left rfl]
    apply adjust_at
    rw [openStar,mem_preimage,node,read_warp hC hc]
    exact star_self _
  · rw [ite_eq_right he]
    apply adjust_out
    rw [openStar,mem_preimage,node,read_warp hC hc]
    exact fun h => he (star_only h)

lemma push_tiled (hC : RegularBox C l) (ht : Tiled f (box C))
    (hb : point a ∈ C.carrier → ∀ c, point c ∈ C.carrier →
      dist b (f (node c)) ≤ 2 * allowance T * l) : Tiled (push f a b) (box C) := by
  by_cases ha : point a ∈ C.carrier
  · exact ht.move (box_convex C) (mem_image_of_mem _ ha) (protect hC ha ht (hb ha)) (box_exit hC.up ha)
  exact ht.congr (outside hC.up ha).symm

lemma push_eq (hC : RegularBox C l) (ht : Tiled f (box C)) (h : EqOn f g (box C))
    (hb : point a ∈ C.carrier → ∀ c, point c ∈ C.carrier →
      dist b (f (node c)) ≤ 2 * allowance T * l) :
    EqOn (push f a b) (push g a b) (box C) := by
  by_cases ha : point a ∈ C.carrier
  swap
  · exact (outside hC.up ha).trans (h.trans (outside hC.up ha).symm)
  have hf := protect hC ha ht (hb ha)
  have hg := protect hC ha (ht.congr h) (b := b) fun c hc => by
    rw [← h (show node c ∈ box C from mem_image_of_mem _ hc)]
    exact hb ha _ hc
  intro x hx
  by_cases he : x = node a
  · subst x
    rw [push_node hC.up ha,push_node hC.up ha,ite_eq_left rfl,ite_eq_left rfl]
  by_cases hd : dist b (f x) ≤ dist (node a) x
  · have hd' := hd
    rw [h hx] at hd'
    rw [push,push,adjust_stay hd,adjust_stay hd',h hx]
  have h0 : node a ∈ box C := mem_image_of_mem _ ha
  obtain ⟨y,hy,hv,t,hu,rfl⟩ := meet_boundary ht (box_convex C) h0 hf (box_exit hC.up ha)
    hx he (lt_of_not_ge hd)
  have h₁ := (Ray.from_cell ht (box_convex C) h0 hy hv hu).update hf hx
  rw [h hy] at hv h₁
  exact h₁.trans ((Ray.from_cell (ht.congr h) (box_convex C) h0 hy hv hu).update hg hx).symm

end Fine

end Gromov.EqualMetrics.Folding
end
