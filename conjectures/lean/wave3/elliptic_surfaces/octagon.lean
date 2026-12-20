module
public import wave3.elliptic_surfaces.transition
public import wave3.elliptic_surfaces.perpendicular
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval RealInnerProductSpace ContDiff
open Topology Filter
variable {U : Type} [TopologicalSpace U] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]

/-- On a hyperbolic octagon with opposite edges identified, no isometric
immersion into four-space admits a positive unit normal. -/
theorem octagon (P : Octagon U) (z : C(U, Plane)) (f N : Plane → V)
    (h : PositiveNormal z f N) (hg : Glued P z f N) : False := by
  obtain ⟨hl,hn,hp⟩ := h
  let X := tangent f ex
  let Y := tangent f ey
  let M := fourth X Y N
  have dm (i) : DifferentiableAt ℝ M (z i) := by
    have hs := (hl i).self_of_nhds.1
    exact fourth_diff ((immersion_smooth (X := X) (u := ex) hs EventuallyEq.rfl).differentiableAt
      (by simp)) ((immersion_smooth (X := Y) (u := ey) hs EventuallyEq.rfl).differentiableAt
        (by simp)) (hn i)
  apply no_immersion P z f N M
  have both (i : Fin 4) (t : I) :=
    hg i t
  refine ⟨?_,fun i => ⟨(hn i).continuousAt,dm i⟩,hp,?_,?_⟩
  · intro i
    filter_upwards [hl i] with w hw
    obtain ⟨hs,xx,xy,yy,nx,ny,nn⟩ := hw
    exact ⟨hs,fourth_ortho xx xy yy nx ny nn,xx⟩
  · intro i t
    obtain ⟨g,θ,e,a,r,hf,_⟩ := both i t
    have hs := (hl (P.edge (Fin.natAdd 4 i) (unitInterval.symm t))).self_of_nhds.1
    rw [← e] at hs
    rw [← e,← a]
    exact transform r.self_of_nhds (hs.differentiableAt (by simp)) hf
  · intro i t
    obtain ⟨g,θ,e,a,r,hf,hN⟩ := both i t
    have hM := dm (P.edge (Fin.natAdd 4 i) (unitInterval.symm t))
    have hs := hl (P.edge (Fin.natAdd 4 i) (unitInterval.symm t))
    rw [← e] at hs hM
    rw [← e,← a]
    apply transform r.self_of_nhds hM
    filter_upwards [r,hf.eventuallyEq_nhds,hN,
      r.self_of_nhds.1.continuousAt.eventually hs] with w hw fw nw sw
    obtain ⟨hx,hy⟩ := transform hw (sw.1.differentiableAt (by simp)) fw
    change N (g w) = N w at nw
    change cross4 (tangent f ex (g w)) (tangent f ey (g w)) (N (g w)) =
      cross4 (tangent f ex w) (tangent f ey w) (N w)
    rw [hx,hy,nw,cross4_rotate]
end Wave3.Elliptic
