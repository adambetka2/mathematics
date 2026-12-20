module
public import wave3.elliptic_surfaces.gauss
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped unitInterval RealInnerProductSpace ContDiff
open Topology
variable {U : Type} [TopologicalSpace U] {P : Octagon U} {z : U → Plane}
  {F : Frame} {A B : Form U}

def dn (F : Frame) (u w : Plane) := s w • D u F.M w

lemma normal_deriv {w : Plane} {T : Plane → V}
    (hm : DifferentiableAt ℝ F.M w) (ht : DifferentiableAt ℝ T w)
    (h : ∀ᶠ p in 𝓝 w, ⟪F.M p,T p⟫ = 0) (u : Plane) :
    ⟪dn F u w,T w⟫ = -⟪F.M w,s w • D u T w⟫ := by
  have he : (fun p => ⟪F.M p,T p⟫) =ᶠ[𝓝 w] fun _ => (0:ℝ) := h
  have eq := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_inner_apply ℝ hm ht] at eq
  simp at eq
  simp only [dn,D,real_inner_smul_left,real_inner_smul_right]
  linear_combination s w * eq

lemma entries (h : Adapted P z F A B) (i : U) :
    ⟪dn F ex (z i),F.X (z i)⟫ = -B.a i ∧
    ⟪dn F ey (z i),F.X (z i)⟫ = -B.b i ∧
    ⟪dn F ex (z i),F.Y (z i)⟫ = -B.b i ∧
    ⟪dn F ey (z i),F.Y (z i)⟫ = -B.c i := by
  obtain ⟨hx,hy,hm⟩ := h.smooth i
  have o := (h.localFrame i).self_of_nhds.1
  have q := h.coeff i
  have e₁ := normal_deriv hm (hx.differentiableAt (by simp))
    ((h.localFrame i).mono fun _ hw => hw.1.mx)
  have e₂ := normal_deriv hm (hy.differentiableAt (by simp))
    ((h.localFrame i).mono fun _ hw => hw.1.my)
  simp only [e₁,e₂,q.1,q.2.1,q.2.2.1,q.2.2.2,inner_add_right,
    real_inner_smul_right,o.mx,o.my,o.mn,o.mm,mul_zero,zero_add,mul_one,and_self]

lemma matches_form (h : Adapted P z F A B) {i j : U} {θ : ℝ}
    (p : Pair F.X F.Y (z i) (z j) θ)
    (r : Pair (dn F ex) (dn F ey) (z i) (z j) θ) : Matches B i j θ := by
  obtain ⟨a,b,c,d⟩ := entries h i
  obtain ⟨e,f,g,k⟩ := entries h j
  simp only [p.1,p.2,r.1,r.2,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,e,f,g,k] at a b c d
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [d]⟩

theorem no_adapted [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (h : Adapted P z F A B) : False := by
  apply obstruction P
  refine ⟨A,B,h.positive,fun i => ?_,fun i t => ?_⟩
  · exact curvature (h.smooth i).1 (h.smooth i).2.1 (h.localFrame i) (h.coeff i)
  · exact matches_form h (h.edges i t).1 (h.edges i t).2
end Wave3.Elliptic
