import fibration.extensions
open Wave3.Lift

example {A : Type} [TopologicalSpace A] {q : ℕ}
    (u v : Fam A) (hu : Speed u) (hv : Speed v)
    (F : Fin q → Fam A) (hF : Curve F u) :
    ∃ G : Fin q → Fam A, Curve G v ∧ ∀ a, u a = v a → ∀ i, G i a = F i a :=
  circle A q u v hu hv F hF

#print axioms Wave3.Lift.circle
#print axioms Wave3.Lift.serre_homotopy_lifting_circle
#print axioms Wave3.Lift.product_torus_transport
#print axioms Wave3.Lift.product_torus_homotopy_lifting
#print axioms Wave3.Lift.torus_free_dim_bound
#print axioms Wave3.Lift.torus_free_dim_bound_three
#print axioms Wave3.Lift.curved_target_transport
#print axioms Wave3.Lift.curved_target_homotopy_lifting
#print axioms Wave3.Lift.homogCurvedMetric_angularWarped
#print axioms Wave3.Lift.contDiff_polyWarpedMetric
#print axioms Wave3.Lift.homogCurvedMetric_polyWarped
#print axioms Wave3.Lift.genuine_free_torus2_r6
#print axioms Wave3.Lift.genuine_free_torus2_r6_compact
