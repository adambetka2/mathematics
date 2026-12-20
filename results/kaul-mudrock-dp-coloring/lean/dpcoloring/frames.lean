import dpcoloring.count
import dpcoloring.expansion
namespace DP.Cube
open scoped Classical
noncomputable section
variable {q : ℕ}

-- The third coordinate is just an edge tag. Each raw edge has its own arbitrary matching.
abbrev Raw (q : ℕ) := Edge → Equiv.Perm (Lab q)
def legal (A : Raw q) (x : Assignment q) : Prop :=
  ∀ e ∈ edges, A e (x e.1) ≠ x e.2.1
def rawCount (A : Raw q) : ℝ := Fintype.card {x : Assignment q // legal A x}

def frame (A : Raw q) (v : Vertex) : Equiv.Perm (Lab q) :=
  let step (u v : Vertex) := A (u,v,0)
  match v.val with
  | 0 => 1
  | 1 | 2 | 4 | 8 | 10 | 12 | 14 | 16 | 18 => step 0 v
  | 3 | 5 | 15 | 17 | 19 => step 1 v * step 0 1
  | 6 | 11 | 13 => step 2 v * step 0 2
  | 7 => step 3 v * (step 1 3 * step 0 1)
  | _ => step 4 v * step 0 4

def normalize (A : Raw q) : Cover q := fun i =>
  if i = 64 then 1 else
    let e := edges[i.val]?.getD (0,0,0)
    (frame A e.2.1).symm * (A e * frame A e.1)

theorem framed (A : Raw q) : normalize A 64 = 1 := by simp [normalize]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem frame_edge (A : Raw q) (e : Edge) (he : e ∈ edges) (x : Lab q) :
    frame A e.2.1 ((letter e.2.2).run (normalize A) x) =
    A e (frame A e.1 x) := by
  by_cases h : e.2.2 = 0
  · have hh : frame A e.2.1 x = A e (frame A e.1 x) := by
      simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | norm_num at h
    rw [h]; exact hh
  · suffices hh : (letter e.2.2).run (normalize A) =
        (frame A e.2.1).symm * (A e * frame A e.1) by
      rw [hh]
      exact (frame A e.2.1).apply_symm_apply _
    simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact False.elim (h rfl) | rfl

def assignmentEquiv (A : Raw q) :
    {x : Assignment q // proper (normalize A) edges x} ≃ {x : Assignment q // legal A x} where
  toFun x := ⟨fun v => frame A v (x.val v),by
    intro e he hm
    apply x.property e he
    apply (frame A e.2.1).injective
    rw [frame_edge A e he]
    exact hm⟩
  invFun x := ⟨fun v => (frame A v).symm (x.val v),by
    intro e he hm
    apply x.property e he
    unfold matchEdge at hm
    have hh := congrArg (frame A e.2.1) hm
    rw [frame_edge A e he] at hh
    simpa using hh⟩
  left_inv x := Subtype.ext (funext fun v => (frame A v).symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun v => (frame A v).apply_symm_apply _)

theorem gauge_count (A : Raw q) : rawCount A = cardinality (normalize A) edges := by
  unfold rawCount cardinality
  rw [Fintype.card_congr (assignmentEquiv A)]

theorem full_range (q : ℕ) :
    {z : ℝ | ∃ A : Raw q, rawCount A = z} =
    {z : ℝ | ∃ p : Cover q, p 64 = 1 ∧ cardinality p edges = z} := by
  ext z
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨normalize A,framed A,(gauge_count A).symm⟩
  · rintro ⟨p,_,rfl⟩
    exact ⟨fun e => (letter e.2.2).run p,rfl⟩

end
end DP.Cube
