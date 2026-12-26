module

public import Gromov.EqualMetrics.Cubes

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


def margin (T : Type) [Fintype T] : ℝ := (2 * diameter T)⁻¹

lemma margin_pos (T : Type) [Fintype T] : 0 < margin T :=
  inv_pos.mpr (mul_pos two_pos (diameter_pos T))

lemma opposite {u : ℝ} {a : ℤ} (hi : |u - (a : ℝ)| = 1) : ∃ w : ℤ, u = (w : ℝ) := by
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hi with h|h
  · exact ⟨a + 1,by push_cast; linarith⟩
  · exact ⟨a - 1,by push_cast; linarith⟩

lemma Cube.neighbor (ha : point a ∈ C.carrier) (hx : x ∈ C.carrier)
    (hout : x ∉ starBox a) :
    ∃ c : Node T, point c ∈ C.carrier ∧ dist (point a) x ^ 2 - dist (point c) x ^ 2 = 1 := by
  change ¬∀ i, |x i - (a i : ℝ)| < 1 at hout
  obtain ⟨i,hi⟩ := not_forall.mp hout
  have he : |x i - (a i : ℝ)| = 1 := le_antisymm (Cube.delta hx ha i) (not_lt.mp hi)
  obtain ⟨w,hw⟩ := opposite he
  refine ⟨Function.update a i w,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [point_coord,Function.update_self,← hw]
      exact hx i
    · rw [point_coord,Function.update_of_ne hj]
      exact ha j
  · rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
    · rw [point_coord,point_coord,Function.update_self,← hw,dist_self,dist_comm,Real.dist_eq,he]
      norm_num
    · intro j _ hj
      rw [point_coord,point_coord,Function.update_of_ne hj,sub_self]
    · simp

omit [DecidableEq T] in
lemma margin_le {d l : ℝ} (hd : d ≤ diameter T) (hl : l ≤ diameter T)
    (hd0 : 0 ≤ d) (hl0 : 0 ≤ l) (he : d ^ 2 - l ^ 2 = 1) : margin T ≤ d - l := by
  have hdl : 0 ≤ d-l := sub_nonneg.mpr (by nlinarith)
  rw [margin,inv_le_iff_one_le_mul₀ (mul_pos two_pos (diameter_pos T))]
  nlinarith [mul_le_mul_of_nonneg_right (show d+l ≤ 2*diameter T by linarith) hdl]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : A T → F} {b : F}

omit [InnerProductSpace ℝ F] in
lemma Cube.guard (ha : point a ∈ C.carrier) (h : Tiled f C.carrier)
    (hb : ∀ c, point c ∈ C.carrier → dist b (f (point c)) ≤ margin T) :
    Guard f C.carrier (point a) b (starBox a) := by
  intro x hx hout
  obtain ⟨c,hc,he⟩ := Cube.neighbor ha hx hout
  have hd := margin_le (Cube.bound ha hx) (Cube.bound hc hx) dist_nonneg dist_nonneg he
  exact (dist_triangle b (f (point c)) (f x)).trans
    ((add_le_add (hb c hc) (h.short C.convex hc hx)).trans (by linarith))

def move (f : A T → F) (a : Node T) (b : F) : A T → F := adjust f (point a) b (starBox a)

omit [DecidableEq T] in
lemma move_at (f : A T → F) (a : Node T) (b : F) : move f a b (point a) = b :=
  adjust_at (star_self a)

omit [DecidableEq T] in
lemma move_other (f : A T → F) (a : Node T) (b : F) (hc : c ≠ a) :
    move f a b (point c) = f (point c) := adjust_out fun h => hc (star_only h)

lemma Cube.move (h : Tiled f C.carrier)
    (hb : point a ∈ C.carrier → ∀ c, point c ∈ C.carrier → dist b (f (point c)) ≤ margin T) :
    Tiled (Folding.move f a b) C.carrier := by
  by_cases ha : point a ∈ C.carrier
  · exact h.move C.convex ha (Cube.guard ha h (hb ha)) (Cube.exit ha)
  · exact h.congr fun _ hx => (adjust_out fun hw => ha (Cube.vertex hx hw)).symm

end Gromov.EqualMetrics.Folding
end
