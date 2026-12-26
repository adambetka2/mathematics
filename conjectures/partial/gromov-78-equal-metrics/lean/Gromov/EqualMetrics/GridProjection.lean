module

public import Gromov.EqualMetrics.VertexMotion

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


def mesh (P : Set (Cube T)) : Set (A T) := ⋃ C ∈ P, C.carrier

variable {P : Set (Cube T)}

omit [Fintype T] in
lemma mesh_compact (hP : P.Finite) : IsCompact (mesh P) :=
  hP.isCompact_biUnion fun C _ => C.compact

omit [Fintype T] in
lemma low_mem (C : Cube T) : point C.low ∈ C.carrier := by
  intro i
  by_cases hi : i ∈ C.axes <;> simp [Cube.high,hi]

lemma mesh_tiled {F : Type} [NormedAddCommGroup F] {f : A T → F}
    (hP : P.Finite) (ht : ∀ C ∈ P, Tiled f C.carrier) : Tiled f (mesh P) := by
  choose! S hs he hc using ht
  refine ⟨⋃ C ∈ P, S C,hP.biUnion hs,?_,?_⟩
  · intro U hU
    obtain ⟨C,hC,hU⟩ := mem_iUnion₂.mp hU
    exact ⟨fun _ h => mem_biUnion hC ((he C hC U hU).1 h),(he C hC U hU).2⟩
  · intro x hx
    obtain ⟨C,hC,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨U,hU,hxU⟩ := hc C hC x hx
    exact ⟨U,mem_biUnion hC hU,hxU⟩

def shrink (T : Type) [Fintype T] (q : ℕ) : ℝ := margin T / 2 / diameter (Fin q)

lemma shrink_pos (T : Type) [Fintype T] (q : ℕ) : 0 < shrink T q :=
  div_pos (half_pos (margin_pos T)) (diameter_pos _)

def project (e : Fin q → T) (x : A T) : A (Fin q) :=
  shrink T q • (WithLp.toLp 2 fun i : Fin q => x (e i) : A (Fin q))

omit [DecidableEq T] in
lemma project_coord (e : Fin q → T) (x : A T) (i : Fin q) :
    project e x i = shrink T q * x (e i) := rfl

lemma project_bound (e : Fin q → T) (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) :
    dist (project e x) (project e y) ≤ margin T / 2 := by
  unfold project
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (shrink_pos T q)]
  refine (mul_le_mul_of_nonneg_left (dist_bound fun i => Cube.delta hx hy (e i))
    (shrink_pos T q).le).trans_eq ?_
  exact div_mul_cancel₀ _ (diameter_pos _).ne'

lemma grid_fold (hP : P.Finite) (hq : q ≤ Fintype.card T)
    (hc : ∀ C ∈ P, C.axes.card ≤ q) (e : Fin q → T) :
    ∃ f : A T → A (Fin q), Tiled f (mesh P) ∧
      ∀ x ∈ mesh P, dist (f x) (project e x) ≤ diameter T + margin T / 2 := by
  have hr : Realizes P (seed hq) 0 :=
    ⟨fun _ h => seed_tiled hq (hc _ h),fun a _ => seed_vertex hq a⟩
  obtain ⟨f,ht,hu⟩ := realize (v := fun a => project e (point a)) hP hr
    (fun _ _ _ ha _ hc => project_bound e ha hc)
  refine ⟨f,mesh_tiled hP ht,?_⟩
  intro x hx
  obtain ⟨C,hC,hx⟩ := mem_iUnion₂.mp hx
  have ha := low_mem C
  have hh := (ht C hC).short C.convex hx ha
  have he := hu C.low (corner_mem hC ha)
  rw [he] at hh
  exact (dist_triangle _ _ _).trans (add_le_add (hh.trans (Cube.bound hx ha)) (project_bound e ha hx))

end Gromov.EqualMetrics.Folding
end
