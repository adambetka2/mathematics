module

public import Conway99.CycleEnergy

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

namespace Spots

abbrev Spot := Bool × Bool

def opp (p : Spot) : Spot := (!p.1,!p.2)

def step (a : Bool) (p : Spot) : Spot := if a then (!p.1,p.2) else (p.1,!p.2)

lemma opp_opp : ∀ p : Spot, opp (opp p) = p := by decide
lemma opp_ne : ∀ p : Spot, opp p ≠ p := by decide
lemma step_inv : ∀ a p, step a (step a p) = p := by decide
lemma step_ne : ∀ a p, step a p ≠ p := by decide
lemma step_opp : ∀ a p, step a p ≠ opp p := by decide

lemma pairings (f : Spot → Spot) (inv : ∀ p, f (f p) = p) (m : ∀ p, f p ≠ p)
    (n : ∀ p, f p ≠ opp p) : ∃ a : Bool, ∀ p, f p = step a p := by
  let z : Spot := (false,false)
  have h : ∀ p q : Spot, p ≠ z → p ≠ opp z → q ≠ opp z → q ≠ z → q ≠ p →
      ∃ a, p = step a z ∧ q = step a (opp z) := by decide
  have E := h (f z) (f (opp z)) (m z) (n z) (m _) (by simpa only [opp_opp] using n (opp z))
    (fun e => opp_ne z (by rw [← inv (opp z),e,inv]))
  obtain ⟨a,u,v⟩ := E
  have K : ∀ a p, p = z ∨ p = opp z ∨ p = step a z ∨ p = step a (opp z) := by decide
  refine ⟨a,fun p => ?_⟩
  rcases K a p with rfl|rfl|rfl|rfl
  · exact u
  · exact v
  · rw [step_inv,← u,inv]
  · rw [step_inv,← v,inv]

def Fits (p : Spot) (a : Bool) (u : Spot) := u = p ∨ u = opp p ∨ u = step a p

def Row (p b : Spot) (a c d : Bool) (u v w : Spot) :=
  Fits p a u ∧ Fits p c v ∧ Fits p d w ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
  (b ≠ opp p → u ≠ b ∧ v ≠ b ∧ w ≠ b)

instance (p : Spot) (a : Bool) (u : Spot) : Decidable (Fits p a u) := by
  unfold Fits
  infer_instance

instance (p b : Spot) (a c d : Bool) (u v w : Spot) : Decidable (Row p b a c d u v w) := by
  unfold Row
  infer_instance

set_option maxHeartbeats 20000000 in
lemma two_rows : ∀ p b : Spot, p ≠ b → ∀ a c d u v w, Row p b a c d u v w →
    ∀ t, t ≠ u → Row b p a c d t (step c v) (step d w) →
      u ≠ opp p ∧ t ≠ step a u := by decide +kernel

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 10000000 in
lemma cross_rows : ∀ p b : Spot, p ≠ b → ∀ a c d v w, Row p b a c d p v w →
    v ≠ step a p → w ≠ step a p →
    Row b p a c d b (step c v) (step d w) →
    step c v ≠ step a b → step d w ≠ step a b →
    a ≠ c ∧ a ≠ d := by decide +kernel

end Spots

end Conway99.Cells
