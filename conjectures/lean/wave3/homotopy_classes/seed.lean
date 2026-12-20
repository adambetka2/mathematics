module
public import wave3.homotopy_classes.pivot
public import wave3.homotopy_classes.spin
public import wave3.homotopy_classes.calculus
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Wave3.MixedHessian Matrix Real
open scoped ContDiff

lemma seed_frame : frame order3 Tri.F = Tri.M := by
  funext x
  ext i j
  fin_cases j <;> rfl

private lemma periodic_entry {f : Tri.P → ℝ} (hf : Periodic f) (s : Slot (Fin 3)) :
    Periodic (fun x => entry f x s) := by
  rcases s with i|⟨i,j⟩
  · exact hf.first i
  · exact (hf.first j).first i

lemma seed_circuit : Circuit (fun t => Tri.M ![0,0,t]) := by
  have hp (i j : Fin 9) : Periodic (fun x => Tri.M x i j) := by
    rw [← seed_frame]
    exact periodic_entry (Tri.regular i) (order3 j)
  refine ⟨fun i j => ?_,fun t => ?_,fun t => Tri.nonsing _⟩
  · apply (hp i j).smooth.comp (f := fun t : ℝ => ![0,0,t])
    apply contDiff_pi.mpr
    intro k
    fin_cases k <;> simp <;> fun_prop
  · ext i j
    have hh : (![0,0,t+2*π] : Tri.P) = ![0,0,t] + (2*π) • e (2 : Fin 3) := by
      funext k
      fin_cases k <;> simp [e]
    rw [hh]
    exact (hp i j).period 2 _

private lemma rotate (j k i : Fin 9) (θ : ℝ) (v : Space (Fin 9)) :
    (rot j k θ *ᵥ v) i =
    if i = j then cos θ * v j - sin θ * v k
    else if i = k then sin θ * v j + cos θ * v k else v i := by
  change rot j k θ i ⬝ᵥ v = _
  by_cases h : i = j
  · have eq : rot j k θ i = cos θ • (1 : Mat (Fin 9)) j - sin θ • (1 : Mat (Fin 9)) k := by
      funext l; simp [rot,givens,h]
    rw [eq,sub_dotProduct,smul_dotProduct,smul_dotProduct,Spin.row,Spin.row,ite_eq_left h]
    rfl
  by_cases g : i = k
  · have eq : rot j k θ i = sin θ • (1 : Mat (Fin 9)) j + cos θ • (1 : Mat (Fin 9)) k := by
      funext l; simp [rot,givens,g,show k ≠ j by grind]
    rw [eq,add_dotProduct,smul_dotProduct,smul_dotProduct,Spin.row,Spin.row,ite_eq_right h,ite_eq_left g]
    rfl
  have eq : rot j k θ i = (1 : Mat (Fin 9)) i := by
    funext l; simp [rot,givens,h,g]
  rw [eq,Spin.row,ite_eq_right h,ite_eq_right g]

private def A (u v : ℝ) : Mat (Fin 9) :=
  rot 0 1 u * rot 2 3 v * rot 4 5 (u+v) * rot 6 7 (u-v)

set_option maxHeartbeats 1600000 in
private lemma translate (u v : ℝ) (x : Tri.P) (i : Fin 9) :
    Tri.F i (x + ![u,v,0]) = (A u v *ᵥ fun j => Tri.F j x) i := by
  have h (w : Fin 3 → ℤ) : angle w (![u,v,0] : Tri.P) = w 0 * u + w 1 * v := by
    simp [angle_apply,Fin.sum_univ_succ]
  unfold A
  generalize hs : (![u,v,0] : Tri.P) = a at *
  fin_cases i <;> simp [← mulVec_mulVec,rotate,Tri.F,modR,modI,wave,map_add,h,Tri.z,Tri.w,
    Real.sin_add,Real.cos_add,sub_eq_add_neg] <;> ring

private lemma shiftD (f : Tri.P → ℝ) (a : Tri.P) (i : Fin 3) :
    D (fun y => f (y+a)) i = fun x => D f i (x+a) := by
  funext x
  rw [D,D,fderiv_comp_add_right]

private lemma shift_entry (f : Tri.P → ℝ) (a x : Tri.P) (s : Slot (Fin 3)) :
    entry f (x+a) s = entry (fun y => f (y+a)) x s := by
  rcases s with i|⟨i,j⟩
  · simp only [entry,shiftD]
  · simp only [entry,H,shiftD]

private lemma scaleD {f : Tri.P → ℝ} (hf : Periodic f) (r : ℝ) (i : Fin 3) :
    D (r • f) i = r • D f i := by
  funext x
  simp [D,fderiv_const_smul (hf.smooth.differentiable (by simp) x)]

private lemma scale_entry {f : Tri.P → ℝ} (hf : Periodic f) (r : ℝ) (x : Tri.P)
    (s : Slot (Fin 3)) : entry (r • f) x s = r * entry f x s := by
  rcases s with i|⟨i,j⟩
  · simp [entry,scaleD hf]
  · simp [entry,H,scaleD hf,scaleD (hf.first j)]

lemma seed_factor (x : Space (Fin 3)) :
    Tri.M x = rot 0 1 (x 0) * rot 2 3 (x 1) * rot 4 5 (x 0+x 1) *
      rot 6 7 (x 0-x 1) * Tri.M ![0,0,x 2] := by
  let y : Tri.P := ![0,0,x 2]
  let a : Tri.P := ![x 0,x 1,0]
  let B := A (x 0) (x 1)
  have ex : x = y+a := by funext i; fin_cases i <;> simp [a,y]
  change Tri.M x = B * Tri.M y
  rw [← seed_frame]
  ext i j
  have hh : (fun z => Tri.F i (z+a)) = (fun z => ∑ k, (B i k • Tri.F k) z) :=
    funext fun z => translate _ _ z i
  have hp (k) : Periodic (B i k • Tri.F k) := by
    exact Periodic.mul (f := fun _ => B i k) ⟨contDiff_const,fun _ _ => rfl⟩ (Tri.regular k)
  change entry (Tri.F i) x (order3 j) = _
  rw [ex,shift_entry,hh,sum_entry hp]
  exact Finset.sum_congr rfl fun k _ => scale_entry (Tri.regular k) (B i k) _ _
end Wave3.Classes
