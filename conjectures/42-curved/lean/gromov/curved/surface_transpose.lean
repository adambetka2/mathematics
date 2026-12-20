module

public import gromov.curved.surface_plan

@[expose] public section

/-! Transposition in the fixed ambient frame produces the normalized metric variation. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

open Gromov.Universal Gromov.Jets
variable {S : Type*} [CommRing S] [Algebra ℝ S] (M : Realization 2 12 S)

def operation (j : Fin 3) : (Fin 12 → S) →+ S where
  toFun y :=
    ![M.D 0 (y 0), M.D 1 (y 0) + M.D 0 (y 1), M.D 1 (y 1)] j -
    (M.ev (model.a j) * y 0 + M.ev (model.t j) * y 1 + M.ev (model.u j) * y 2 +
      M.ev (model.v j) * y 3)
  map_zero' := by fin_cases j <;> simp
  map_add' := by intro x y; fin_cases j <;> simp [mul_add] <;> abel

lemma operation_apply (j : Fin 3) (y : Fin 12 → S) : operation M j y =
    ![M.D 0 (y 0), M.D 1 (y 0) + M.D 0 (y 1), M.D 1 (y 1)] j -
    (M.ev (model.a j) * y 0 + M.ev (model.t j) * y 1 + M.ev (model.u j) * y 2 +
      M.ev (model.v j) * y 3) := rfl

lemma read_raw (i j : Fin 3) (h : S) :
    M.adj (slot i) h (raw j) = if j = i then h else 0 := by
  simpa [raw,slot_inj.eq_iff] using M.adj_value (slot i) (slot j) h 1

lemma read_row (i : Fin 3) (h : S) (a : Triple Pol) :
    M.adj (slot i) h (eval a raw) = M.ev (a i) * h := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;> simp [eval,M.adj_scale,read_raw]

lemma transposed (j : Fin 3) (r : Fin 12) (h : S) :
    M.adj (slot j) h (adjoint r) = operation M j (Pi.single r (-h)) := by
  rw [operation_apply]
  have hi : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  by_cases h0 : r = 0
  · subst r
    rcases hi with rfl|rfl|rfl <;> simp [adjoint,M.adj_next,read_raw,read_row]
  by_cases h1 : r = 1
  · subst r
    rcases hi with rfl|rfl|rfl <;> simp [adjoint,M.adj_next,read_raw,read_row]
  by_cases h2 : r = 2
  · subst r
    rcases hi with rfl|rfl|rfl <;> simp [adjoint,read_row]
  by_cases h3 : r = 3
  · subst r
    rcases hi with rfl|rfl|rfl <;> simp [adjoint,read_row]
  rcases hi with rfl|rfl|rfl <;>
    simp [adjoint,h0,h1,h2,h3,Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3]

theorem transpose (a : Ops) (j : Fin 3) (h : S) :
    operation M j (Plan.run M a h) = M.adj (slot j) h (formal a) := by
  induction a generalizing h with
  | zero => simp [Plan.run,formal]
  | add a b ha hb => rw [Plan.run,formal,map_add,map_add,ha,hb]
  | scale f a ha => rw [Plan.run,formal,ha,M.adj_scale]
  | word r l => rw [Plan.run,formal,M.adj_word,transposed]

theorem solve {Y : Program} {b : Pol} (ha : Inverse Y b)
    (c : S) (hc : M.ev b * c = 1) (g : SymSlot 2 → S) (j : Fin 3) :
    operation M j (Plan.solve M Y c g) = g (slot j) := by
  simp only [Plan.solve,map_sum,transpose,ha _,M.adj_value,← mul_assoc,hc,one_mul]
  simp

end Gromov.Curved.Surface
end
