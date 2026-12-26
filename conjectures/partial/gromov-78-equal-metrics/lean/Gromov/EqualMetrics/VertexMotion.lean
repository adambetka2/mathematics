module

public import Gromov.EqualMetrics.OrderedFold
public import Gromov.EqualMetrics.Boundary

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]


def Corners (P : Set (Cube T)) : Set (Node T) := ⋃ C ∈ P, {a | point a ∈ C.carrier}

variable {P : Set (Cube T)}

lemma corners_finite (h : P.Finite) : (Corners P).Finite :=
  h.biUnion fun C _ => C.vertices

omit [Fintype T] in
lemma corner_mem {C : Cube T} {a : Node T} (h : C ∈ P) (ha : point a ∈ C.carrier) :
    a ∈ Corners P := mem_biUnion h ha

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : A T → F} {u v : Node T → F}

def Realizes (P : Set (Cube T)) (f : A T → F) (u : Node T → F) : Prop :=
  (∀ C ∈ P, Tiled f C.carrier) ∧ ∀ a ∈ Corners P, f (point a) = u a

lemma step (hP : P.Finite) (h : Realizes P f u)
    (huv : ∀ a ∈ Corners P, dist (v a) (u a) ≤ margin T / 2)
    (hv : ∀ C ∈ P, ∀ a, point a ∈ C.carrier → ∀ c, point c ∈ C.carrier →
      dist (v a) (v c) ≤ margin T / 2) : ∃ g, Realizes P g v := by
  classical
  have H (S : Finset (Node T)) :
      ∃ g, Realizes P g (fun a => if a ∈ S then v a else u a) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f,by simpa using h⟩
    | @insert a S _ha ih =>
      obtain ⟨g,hg,hc⟩ := ih
      refine ⟨move g a (v a),?_,?_⟩
      · intro C hC
        refine Cube.move (hg C hC) ?_
        intro hA c hB
        have hcv := corner_mem hC hB
        rw [hc c hcv]
        have hd := hv C hC a hA c hB
        dsimp only
        split
        · linarith [margin_pos T]
        · linarith [dist_triangle (v a) (v c) (u c),huv c hcv]
      · intro c hh
        by_cases e : c = a
        · subst c
          simp [move_at]
        · rw [move_other _ _ _ e,hc c hh]
          simp [e]
  obtain ⟨g,hg,hv⟩ := H (corners_finite hP).toFinset
  exact ⟨g,hg,fun a ha => (hv a ha).trans (ite_eq_left (by simpa))⟩

omit [InnerProductSpace ℝ F] in
lemma increments (hP : P.Finite) (u : Node T → F) :
    ∃ N : ℕ, (0:ℝ) < N ∧ ∀ a ∈ Corners P, ‖u a‖ / N ≤ margin T / 2 := by
  obtain ⟨B,hB⟩ := ((corners_finite hP).image fun a => ‖u a‖).bddAbove
  have hm : 0 < margin T / 2 := half_pos (margin_pos T)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (B / (margin T / 2)))
  obtain ⟨h0,hb⟩ := max_lt_iff.mp hN
  refine ⟨N,h0,fun a ha => (div_le_iff₀ h0).mpr ?_⟩
  rw [mul_comm]
  exact (hB (mem_image_of_mem _ ha)).trans ((div_lt_iff₀ hm).mp hb).le

lemma realize (hP : P.Finite) (h : Realizes P f 0)
    (hv : ∀ C ∈ P, ∀ a, point a ∈ C.carrier → ∀ c, point c ∈ C.carrier →
      dist (v a) (v c) ≤ margin T / 2) : ∃ g, Realizes P g v := by
  obtain ⟨N,hN,hd⟩ := increments hP v
  let w (j : ℕ) (a : Node T) := (j / (N : ℝ)) • v a
  have H : ∀ j : ℕ, j ≤ N → ∃ g, Realizes P g (w j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨f,by simpa [w,Pi.zero_def] using h⟩
    | succ j ih =>
      intro hj
      obtain ⟨g,hg⟩ := ih (Nat.le_of_succ_le hj)
      refine step hP hg ?_ ?_
      · intro a ha
        unfold w
        rw [dist_eq_norm,← sub_smul,← sub_div,Nat.cast_succ,add_sub_cancel_left,
          norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),one_div,inv_mul_eq_div]
        exact hd a ha
      · intro C hC a ha c hc
        have hj' : ((j+1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hj)
        unfold w
        rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left dist_nonneg hj').trans (hv C hC a ha c hc)
  simpa [w,div_self hN.ne'] using H N le_rfl

end Gromov.EqualMetrics.Folding
end
