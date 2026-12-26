module

public import Conway99.AxisRouting
public import Conway99.DegreeCertificates
public import Conway99.DiagramOrder

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

open Finset

variable {V : Type*} {S : Finset V} {g : Matrix7}

theorem price_bound (r : Routing S g) (o : ∀ i j, g i j + g j i ≤ 1) (s : Sorted g) :
    rows g = cyclic ∨ 8 * order g ≤ 112 + 7 * ∑ y ∈ S, r.price y := by
  have h := r.legal o
  have cap := h.order_le
  by_cases small : order g ≤ 14
  · exact Or.inr (by omega)
  by_cases two : ∃ d, incoming g d = 2
  · obtain ⟨d,e⟩ := two
    have := r.small_head e
    exact Or.inr (by omega)
  obtain ⟨cs,ok⟩ := certificates (degrees_case h s (by omega) cap (not_exists.mp two))
  obtain ⟨c,p⟩ := verify_mem ok (listed h s)
  rcases valid_of_certificate h p with eq | cert
  · exact Or.inl eq
  · have := r.valid_bound cert
    exact Or.inr (by omega)

def cycleMatrix (a b : Node) : ℕ := bit (entry cyclic b) a

lemma cycle_eq (h : Legal g) (eq : rows g = cyclic) : g = cycleMatrix := by
  funext a b
  rw [← rows_bit h b a,eq]
  rfl

lemma cycle_order : order cycleMatrix = 18 := by
  simp only [order, incoming, Node, Fin.sum_univ_succ]
  decide +kernel

theorem routing_bound (r : Routing S g) (o : ∀ i j, g i j + g j i ≤ 1) (s : Sorted g)
    (n : ℕ) (p : (∑ y ∈ S, r.price y) ≤ n) (q : g = cycleMatrix → 6 ≤ n) :
    8 * order g ≤ 112 + 7 * n := by
  rcases price_bound r o s with eq | bound
  · have e := cycle_eq (r.legal o) eq
    rw [e,cycle_order]
    have := q e
    omega
  · omega

end Conway99.Axis
