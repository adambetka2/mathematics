module

public import gromov.curved.orbit.family

@[expose] public section

/-! Specializing the twelve-coordinate test to this family leaves a single projective parameter point. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {x y z : K}

lemma step_a (h : Hidden (family x y z) v) :
    next x y z (project v) .a = project (action (family x y z) 2 v) := by
  obtain ⟨ha,hb,hc⟩ := trim h
  have hh := trace h
  simp only [see,project] at hh
  funext i
  cases i <;>
    simp [project,next,action,SymbolPair.term,twist,left,right,family,ha,hb,hc] <;>
    first | ring1 | linear_combination hh

lemma step_b (h : Hidden (family x y z) v) :
    next x y z (project v) .b = project ((-1 : K) • action (family x y z) 1 v) := by
  obtain ⟨ha,hb,hc⟩ := trim h
  have hh := trace h
  simp only [see,project] at hh
  funext i
  cases i <;>
    simp [project,next,action,SymbolPair.term,twist,left,right,family,ha,hb,hc] <;>
    first | ring1 | linear_combination hh

lemma step_c (h : Hidden (family x y z) v) :
    next x y z (project v) .c = project (action (family x y z) 0 v) := by
  obtain ⟨ha,hb,hc⟩ := trim h
  have hh := trace h
  simp only [see,project] at hh
  funext i
  cases i <;>
    simp [project,next,action,SymbolPair.term,twist,left,right,family,ha,hb,hc] <;>
    first | ring1 | linear_combination hh

theorem invisible (h : Hidden (family x y z) v) : Unseen x y z (project v) := by
  have scale (u : Value K) (hu : Hidden (family x y z) u) (r : K) :
      Hidden (family x y z) (r • u) := by simpa only [one_smul] using hu.scale 1 r
  refine ⟨fun a => ∃ u, Hidden (family x y z) u ∧ a = project u,⟨_,h,rfl⟩,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact trace hu
  rintro _ ⟨u,hu,rfl⟩ i
  cases i
  · exact ⟨_,push hu 2,step_a hu⟩
  · exact ⟨_,scale _ (push hu 1) (-1),step_b hu⟩
  · exact ⟨_,push hu 0,step_c hu⟩
  · exact ⟨_,scale _ hu x,by funext i; cases i <;> simp [next,project]⟩
  · exact ⟨_,scale _ hu y,by funext i; cases i <;> simp [next,project]⟩
  exact ⟨_,scale _ hu z,by funext i; cases i <;> simp [next,project]⟩

theorem point [CharZero K] (h : Hidden (family x y z) v) (hv : v ≠ 0) : x = 0 ∧ y = 0 := by
  by_contra ht
  exact hv (project_zero h (separate (invisible h) (not_and_or.mp ht)))

end Gromov.Curved.Conormal.Orbit
end
