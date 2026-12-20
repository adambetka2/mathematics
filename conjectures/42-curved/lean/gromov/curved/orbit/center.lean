module

public import gromov.curved.orbit.moments

@[expose] public section

/-! Recenter the three moments at a scalar r. The common diagonal correction is retained explicitly. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
open Mixed (H Data Block nxt prv axial quadLine skewOf pairing)
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {U : Data K}

def center (U : Data K) (r : K) : Data K :=
  (quadLine U r,fun i j => U.2.1 i j - r * skewOf U.2.2 i j,U.2.2)

def mid (r : K) (v : Value K) (i : H) := m v i - r * g v i
def top (r : K) (v : Value K) (i : H) := u v i - 2*r*m v i + r^2*g v i

variable (r : K)

lemma skew_shift (B : Block K) (C : H → K) (i : H) :
    axial (fun i j => B i j - r * skewOf C i j) i = axial B i + 2*r*C i := by
  fin_cases i <;> simp [axial,nxt,prv,skewOf] <;> ring

lemma centered_trace (h : Hidden (Mixed.pack false U) v) :
    pairing (center U r).1 (g v) + pairing (axial (center U r).2.1) (mid r v) +
      pairing U.2.2 (top r v) = 0 := by
  have he := eq_trace h
  simp only [pairing,center,quadLine,mid,top,skew_shift] at he ⊢
  linear_combination he

lemma centered_cross (B : Block K) (C V : H → K) (l j : H) :
    Mixed.transport (fun i j => B i j - r * skewOf C i j) l j V =
    Mixed.transport B l j V + r*(diag l j (pairing C V) - C l * V j) := by
  fin_cases l <;> fin_cases j <;> simp [Mixed.transport,skewOf,nxt,prv,diag,pairing] <;> ring

lemma centered_g (h : Hidden (Mixed.pack false U) v) (l j : H) :
    g (act (Mixed.pack false U) l v) j =
      flowG (center U r) l (g v) (mid r v) j - r * U.2.2 l * g v j := by
  rw [law_g h]
  simp only [flowG,center,centered_cross,mid,diag,pairing]
  split <;> ring

lemma centered_m (h : Hidden (Mixed.pack false U) v) (l j : H) :
    mid r (act (Mixed.pack false U) l v) j =
      flowM (center U r) l (g v) (mid r v) (top r v) j - r * U.2.2 l * mid r v j := by
  rw [mid,law_g h,law_m h]
  simp only [flowG,flowM,center,centered_cross,skew_shift,quadLine]
  simp only [Mixed.transport,mid,top,diag,pairing]
  split <;> ring

set_option maxHeartbeats 1300000 in
lemma centered_u (h : Hidden (Mixed.pack false U) v) (l j : H) :
    top r (act (Mixed.pack false U) l v) j =
      flowU (center U r) l (mid r v) (top r v) j - r * U.2.2 l * top r v j := by
  rw [top,law_g h,law_m h,law_u h]
  have ht := eq_trace h
  simp only [flowG,flowM,flowU,center,centered_cross,skew_shift,quadLine]
  simp only [Mixed.transport,mid,top,diag,pairing,skew_shift,quadLine] at ht ⊢
  split
  · linear_combination -r * ht
  ring

end Gromov.Curved.Conormal.Orbit
end
