import wave3.elliptic_surfaces.bolza
open Wave3.Elliptic
open scoped RealInnerProductSpace ContDiff ComplexConjugate
open Topology

/-- Audit with pointwise smoothness and metric equalities throughout the disk.
No angle, determinant gluing, second normal, or Gauss identity is given. -/
example (f N : Plane → V)
    (smooth : ∀ u, ‖point u‖ < 1 → ContDiffAt ℝ ∞ f u ∧ DifferentiableAt ℝ N u)
    (metric : ∀ u, ‖point u‖ < 1 →
      let X := tangent f ex u
      let Y := tangent f ey u
      ⟪X,X⟫ = 1 ∧ ⟪X,Y⟫ = 0 ∧ ⟪Y,Y⟫ = 1 ∧
      ⟪N u,X⟫ = 0 ∧ ⟪N u,Y⟫ = 0 ∧ ⟪N u,N u⟫ = 1)
    (elliptic : ∀ u, ‖point u‖ < 1 →
      let X := tangent f ex
      let Y := tangent f ey
      spin ex X N u > 0 ∧ spin ex X N u * spin ey Y N u - spin ey X N u ^ 2 > 0)
    (periods : ∀ (i : Fin 4) (w : ℂ), ‖w‖ < 1 →
      let r := rho ^ i.val
      let a := shift (Real.sqrt (Real.sqrt (1/2)))
      let v := (w - a*r)/(1-a*conj r*w)
      f (coords v) = f (coords w) ∧ N (coords v) = N (coords w)) : False := by
  apply bolza
  refine ⟨f,N,?_,fun i w hw => (periods i w hw).1,fun i w hw => (periods i w hw).2⟩
  refine ⟨?_,fun w => (smooth _ (disk_nhds w).self_of_nhds).2,
    fun w => elliptic _ (disk_nhds w).self_of_nhds⟩
  intro w
  filter_upwards [disk_nhds w] with u hu
  exact ⟨(smooth u hu).1,metric u hu⟩

#print axioms Wave3.Elliptic.bolza
#print axioms Wave3.Elliptic.no_periodic
#print axioms Wave3.Elliptic.octagon
#print axioms Wave3.Elliptic.obstruction
