import wave3.fibration.proof
open Wave3.Lift

example {A : Type} [TopologicalSpace A] {q : ℕ}
    (u v : Fam A) (hu : Speed u) (hv : Speed v)
    (F : Fin q → Fam A) (hF : Curve F u) :
    ∃ G : Fin q → Fam A, Curve G v ∧ ∀ a, u a = v a → ∀ i, G i a = F i a :=
  circle A q u v hu hv F hF

#print axioms Wave3.Lift.circle
