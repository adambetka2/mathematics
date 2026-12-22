module

public import Gromov.TheoryResult.ClearResult
public import Gromov.Curved.Certificate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial Universal
variable {n q : ℕ}

def Misses (P : RingX n q → Prop) (x : Point n q ℝ) :=
  ∀ f, P f → x f = 0

def exceptional (P : RingX n q → Prop) : Ideal (RingX n q) where
  carrier := {g | ∀ x, Misses P x → x g = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {_ _} hf hg x hx => by rw [map_add,hf x hx,hg x hx,zero_add]
  smul_mem' := fun r _ hf x hx => by rw [smul_eq_mul,map_mul,hf x hx,mul_zero]

def Plentiful (P : RingX n q → Prop) :=
  ∀ B : Finset (Index n q), B.card ≤ n → ∃ f, P f ∧ f ≠ 0 ∧ Disjoint f.vars B

theorem certificate (hq : 0 < q) {P : RingX n q → Prop} (hp : Plentiful P) :
    ∃ (b : RingX n q) (S : Finset (Index n q)) (G : Finset (RingX n q)),
      S.Nonempty ∧ Curved.Poly.Cover S G b ∧
        ∀ x : Point n q ℝ, x b ≠ 0 → ∃ f, P f ∧ x f ≠ 0 := by
  classical
  have hh (B : Finset (Index n q)) (hb : B.card ≤ n) :
      ∃ f ∈ exceptional P, f ≠ 0 ∧ Disjoint f.vars B := by
    obtain ⟨f,hf,hn,hd⟩ := hp B hb
    exact ⟨f,fun x hx => hx f hf,hn,hd⟩
  obtain ⟨b,hb,S,G,hs,_,hc⟩ := Curved.Poly.certificate_of hq (exceptional P) hh
  refine ⟨b,S,G,hs,hc,fun x hx => ?_⟩
  by_contra! h
  exact hx (hb x h)

end Gromov.Theory
end
