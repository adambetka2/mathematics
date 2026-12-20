module
public import wave3.elliptic_surfaces.disk
public import wave3.elliptic_surfaces.immersion
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval RealInnerProductSpace ContDiff
open Topology Filter
variable {U : Type} [TopologicalSpace U] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]

theorem no_immersion (P : Octagon U) (z : C(U, Plane)) (f N M : Plane → V) :
    ¬ EllipticImmersion P z f N M := by
  rintro ⟨hl,hn,hp,hf,hm⟩
  let F := frameOf f N M
  have hx (i) : ContDiffAt ℝ ∞ F.X (z i) :=
    immersion_smooth (u := ex) (hl i).self_of_nhds.1 EventuallyEq.rfl
  have hy (i) : ContDiffAt ℝ ∞ F.Y (z i) :=
    immersion_smooth (u := ey) (hl i).self_of_nhds.1 EventuallyEq.rfl
  let A := shape z F.X F.Y N hx hy (fun i => (hn i).1)
  let B := shape z F.X F.Y M hx hy (fun i => (hn i).2.continuousAt)
  apply no_adapted (P := P) (z := z) (F := F) (A := A) (B := B)
  refine ⟨fun i => ⟨hx i,hy i,(hn i).2⟩,?_,?_,hp,fun i t => ⟨hf i t,hm i t⟩⟩
  · intro i
    filter_upwards [(hl i).eventually_nhds] with w hw
    exact ⟨hw.self_of_nhds.2.1,immersion_exists (F := F) hw.self_of_nhds.1
      EventuallyEq.rfl EventuallyEq.rfl (hw.mono fun _ h => h.2)⟩
  · intro i
    exact immersion_equations (F := F) (hl i).self_of_nhds.1
      EventuallyEq.rfl EventuallyEq.rfl ((hl i).mono fun _ h => h.2)
end Wave3.Elliptic
