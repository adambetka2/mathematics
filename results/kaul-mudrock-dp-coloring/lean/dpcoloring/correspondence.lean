import dpcoloring.frames

namespace DP.Cube
open scoped Classical
noncomputable section

/-- Literal full-cover statement using proper assignments, without a tree frame. -/
def RawEventual : Prop :=
  ∃ (P : Polynomial ℝ) (N : ℕ), ∀ q ≥ N,
    IsLeast {z : ℝ | ∃ A : Raw q, rawCount A = z} (P.eval (q : ℝ))

def shortTerms (p : Cover q) :=
  low.eval (q : ℝ) + D p * (q : ℝ)^17 +
    squaresValue p cube.squares * (q : ℝ)^16 +
    evalTerms p ((List.replicate 61 trianglePlusEdge).flatten ++ untwistedSquares ++ diamonds)

/-- Exact interface to the finite table calculation in compile_cube.py.
No cutoff, convergence, spectral or eventual polynomiality premise occurs here. -/
def LowTable : Prop :=
  ∀ (q : ℕ) (p : Cover q), p 64 = 1 →
    (edges.sublists.map (small p)).sum = shortTerms p

theorem counted (h : LowTable) {q : ℕ} (p : Cover q) (ht : p 64 = 1) :
    cardinality p edges = cube.value p := by
  rw [ranked_count, h q p ht]
  let ts := (List.replicate 61 trianglePlusEdge).flatten ++ untwistedSquares ++ diamonds
  change shortTerms p + evalTerms p (tailTerms edges) =
    low.eval (q : ℝ) + D p * (q : ℝ)^17 +
      squaresValue p cube.squares * (q : ℝ)^16 + evalTerms p (ts ++ tailTerms edges)
  unfold shortTerms evalTerms
  simp only [ts,List.map_append,List.sum_append,add_assoc]

theorem raw_not_eventually_polynomial (h : LowTable) : ¬RawEventual := by
  rintro ⟨P,N,hp⟩
  apply cube_not_eventually_polynomial
  refine ⟨P,N,fun q hq => ?_⟩
  have he := hp q hq
  rw [full_range] at he
  have hr : {z : ℝ | ∃ p : Cover q, p 64 = 1 ∧ cardinality p edges = z} =
      {z : ℝ | ∃ p : Cover q, p 64 = 1 ∧ cube.value p = z} := by
    ext z
    constructor
    · rintro ⟨p,ht,rfl⟩
      exact ⟨p,ht,(counted h p ht).symm⟩
    · rintro ⟨p,ht,rfl⟩
      exact ⟨p,ht,counted h p ht⟩
  rw [hr] at he
  exact he

end
end DP.Cube
