module

public import Conway99.AxisRouting
public import Conway99.DegreeCertificates
public import Conway99.DiagramOrder

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

open Finset

variable {V : Type*} {S : Finset V} {g : Matrix7}

def blockMatrix (a b : Node) := bit (entry blockRows b) a

lemma block_eq (h : Legal g) (eq : rows g = blockRows) : g = blockMatrix := by
  funext a b
  rw [← rows_bit h b a,eq]
  rfl

lemma block_order : order blockMatrix = 14 := by
  simp only [order,incoming,Node,Fin.sum_univ_succ]
  decide +kernel

theorem diagram_bound (r : Routing S g) (o : ∀ i j, g i j + g j i ≤ 1) (s : Sorted g) :
    rows g = cyclic ∨ rows g = blockRows ∨
    16 * order g ≤ 200 + 3 * (∑ y ∈ S, r.fee y) ∨
      order g = 17 ∧ 20 ≤ ∑ y ∈ S, r.fee y := by
  have h := r.legal o
  have cap := h.order_le
  by_cases small : order g ≤ 12
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  by_cases p : order g = 21 ∨ ∀ i, incoming g i ≠ 2
  swap
  · push Not at p
    obtain ⟨le,d,e⟩ := p
    have := r.small_head h e
    exact Or.inr (Or.inr (Or.inl (by omega)))
  obtain ⟨cs,ok⟩ := certificates (degrees_case h s (by omega) cap p)
  obtain ⟨c,p⟩ := verify_mem ok (listed h s)
  rcases valid_of_certificate h p with eq | eq | cert
  · exact Or.inl eq
  · exact Or.inr (Or.inl eq)
  · exact Or.inr (Or.inr (r.valid_bound cert))

theorem fee_bound (r : Routing S g) (o : ∀ i j, g i j + g j i ≤ 1) (s : Sorted g) :
    rows g = cyclic ∨ 6 * order g ≤ 84 + ∑ y ∈ S, r.fee y := by
  have h := r.legal o
  have cap := h.order_le
  rcases diagram_bound r o s with eq | eq | t
  · exact Or.inl eq
  · have H := block_eq h eq
    rw [congrArg order H,block_order]
    exact Or.inr (by omega)
  · exact Or.inr (by omega)

def cycleMatrix (a b : Node) : ℕ := bit (entry cyclic b) a

lemma cycle_eq (h : Legal g) (eq : rows g = cyclic) : g = cycleMatrix := by
  funext a b
  rw [← rows_bit h b a,eq]
  rfl

lemma cycle_order : order cycleMatrix = 18 := by
  simp only [order, incoming, Node, Fin.sum_univ_succ]
  decide +kernel

theorem routing_bound (r : Routing S g) (o : ∀ i j, g i j + g j i ≤ 1) (s : Sorted g)
    (n : ℕ) (p : (∑ y ∈ S, r.fee y) ≤ n) (q : g = cycleMatrix → 24 ≤ n) :
    6 * order g ≤ 84 + n := by
  rcases fee_bound r o s with eq | bound
  · have e := cycle_eq (r.legal o) eq
    rw [e,cycle_order]
    have := q e
    omega
  · omega

end Conway99.Axis
