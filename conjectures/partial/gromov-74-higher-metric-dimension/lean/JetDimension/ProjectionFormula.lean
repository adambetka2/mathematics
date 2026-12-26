module

public import JetDimension.GramDerivatives
public import JetDimension.ProjectionKeys

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {j : ℕ} {a b : MI n} {z : Jet n (Fin q) ℝ}

open Formula

def reduced (C : MI n → MI n → Formula n) (a b : MI n) :=
  Formula.sub (.gram a b 0) (C a b)

def correction : List (MI n) → MI n → MI n → Formula n
  | [], _, _ => .num 0
  | x::L, a, b =>
    let R := reduced (correction L)
    Formula.plus (correction L a b) (.mul (.mul (R a x) (R x b)) (.inv (R x x)))

lemma projected {L : List (MI n)} (h : clean z L) (a b : MI n) :
    good z (correction L a b) ∧
    eval z (reduced (correction L) a b) =
      let K := Submodule.span ℝ (vectors z L)
      inner ℝ (perp K (vector z a)) (perp K (vector z b)) := by
  induction L generalizing a b with
  | nil =>
    simp [reduced,correction,good,eval,vectors,perp,mixed_zero]
  | cons x L ih =>
    have H := ih h.2
    have hh (u v : MI n) : good z (reduced (correction L) u v) :=
      ⟨trivial,(H u v).1⟩
    have hn : eval z (reduced (correction L) x x) ≠ 0 := by
      rw [(H x x).2]
      exact perp_norm h.1
    constructor
    · exact ⟨(H a b).1,trivial,⟨hh a x,hh x b⟩,hh x x,hn⟩
    · rw [vectors_cons,perp_update _ _ _ _ h.1,← (H a b).2,← (H a x).2,← (H x b).2,
        ← (H x x).2]
      rw [reduced,eval,correction,eval_plus,eval,eval,eval]
      simp only [reduced,eval]
      ring

lemma projection_pair (h : independent j z) (a b : MI n) :
    inner ℝ (residual j z a) (residual j z b) =
      mixed z a b 0 - eval z (correction (keys n j) a b) := by
  have hh := (projected h.clean a b).2
  rw [vectors_keys] at hh
  exact hh.symm

def small (j : ℕ) (u v : MI n) : Prop :=
  0 < deg u ∧ 0 < deg v ∧ deg u ≤ j ∧ deg v ≤ j ∧ deg u + deg v < 2*j

lemma correction_uses (L : List (MI n)) (hl : ∀ i ∈ L, 0 < deg i ∧ deg i < j)
    (ha : 0 < deg a ∧ deg a ≤ j) (hb : 0 < deg b ∧ deg b ≤ j) :
    uses (fun u v c => small j u v ∧ c = 0) (correction L a b) := by
  induction L generalizing a b with
  | nil => trivial
  | cons x L ih =>
    have hx := hl x List.mem_cons_self
    have H {u v : MI n} := ih (a := u) (b := v) (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    have R (u v : MI n) (hu : 0 < deg u ∧ deg u ≤ j) (hv : 0 < deg v ∧ deg v ≤ j)
        (hs : deg u + deg v < 2*j) :
        uses (fun a b c => small j a b ∧ c = 0) (reduced (correction L) u v) :=
      ⟨⟨⟨hu.1,hv.1,hu.2,hv.2,hs⟩,rfl⟩,H hu hv⟩
    have hx' : 0 < deg x ∧ deg x ≤ j := ⟨hx.1,hx.2.le⟩
    exact ⟨H ha hb,trivial,⟨R a x ha hx' (by omega),R x b hx' hb (by omega)⟩,
      R x x hx' hx' (by omega)⟩

end Wave3.JetDimension.Graded
end
