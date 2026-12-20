module

public import gromov.curved.orbit.limit

@[expose] public section

/-! Write the three cyclic minor actions on the three vectors of moments. The trace relation selects a common representative for the middle moment. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
open Mixed (H Data Block nxt prv axial quadLine skewOf pairing)
variable {K : Type} [Field K] {Ω : Form K} {v : Value K} {U : Data K}

def g (v : Value K) (j : H) := v (sndCol j,false)
def m (v : Value K) (j : H) := v (fstCol j,false)
def u (v : Value K) (j : H) := -v (fstCol j,true)

def act (Ω : Form K) (l : H) (v : Value K) :=
  if l = 1 then (-1 : K) • action Ω 1 v else action Ω (if l = 0 then 2 else 0) v

lemma stable (h : Hidden Ω v) (l : H) : Hidden Ω (act Ω l v) := by
  unfold act
  split
  · simpa only [one_smul] using (push h 1).scale 1 (-1)
  exact push h _

lemma eq_trace (h : Hidden (Mixed.pack false U) v) :
    pairing U.1 (g v) + pairing (axial U.2.1) (m v) + pairing U.2.2 (u v) = 0 := by
  obtain ⟨ha,hb,hc⟩ := trim h
  have hh := h [2] 0
  simp [iter,observe,fstCol,sndCol,action,SymbolPair.term,left,right,twist,
    Mixed.pack,Quadratic.join,skewOf,ha,hb,hc] at hh
  simp [g,m,u,axial,nxt,prv,pairing,fstCol,sndCol]
  linear_combination -hh

def diag (l j : H) (r : K) : K := if j = l then r else 0

def flowG (U : Data K) (l : H) (G V : H → K) (j : H) :=
  Mixed.transport U.2.1 l j G + diag l j (pairing U.2.2 V) - 2*U.2.2 l*V j

def flowM (U : Data K) (l : H) (G V W : H → K) (j : H) :=
  U.1 l * G j + axial U.2.1 l * V j + Mixed.transport U.2.1 l j V +
  diag l j (pairing U.2.2 W) - U.2.2 l * W j

def flowU (U : Data K) (l : H) (V W : H → K) (j : H) :=
  2*U.1 l * V j - diag l j (pairing U.1 V) +
  2*axial U.2.1 l * W j - diag l j (pairing (axial U.2.1) W) + Mixed.transport U.2.1 l j W

set_option maxHeartbeats 1800000 in
lemma law_g (h : Hidden (Mixed.pack false U) v) (l j : H) :
    g (act (Mixed.pack false U) l v) j = flowG U l (g v) (m v) j := by
  obtain ⟨ha,hb,hc⟩ := trim h
  fin_cases l <;> fin_cases j <;>
    simp [act,g,m,fstCol,sndCol,action,SymbolPair.term,left,right,twist,Mixed.pack,
      Quadratic.join,skewOf,flowG,Mixed.transport,nxt,prv,diag,pairing,ha,hb,hc] <;>
    ring

set_option maxHeartbeats 1800000 in
lemma law_m (h : Hidden (Mixed.pack false U) v) (l j : H) :
    m (act (Mixed.pack false U) l v) j = flowM U l (g v) (m v) (u v) j := by
  have ht := eq_trace h
  simp [g,m,u,axial,nxt,prv,pairing,fstCol,sndCol] at ht
  fin_cases l <;> fin_cases j <;>
    simp [act,g,m,u,fstCol,sndCol,action,SymbolPair.term,left,right,twist,Mixed.pack,
      Quadratic.join,skewOf,flowM,Mixed.transport,nxt,prv,diag,pairing,axial] <;>
    first | ring1 | linear_combination -ht

set_option maxHeartbeats 1800000 in
lemma law_u (h : Hidden (Mixed.pack false U) v) (l j : H) :
    u (act (Mixed.pack false U) l v) j = flowU U l (m v) (u v) j := by
  obtain ⟨ha,hb,hc⟩ := trim h
  fin_cases l <;> fin_cases j <;>
    simp [act,m,u,fstCol,action,SymbolPair.term,left,right,twist,Mixed.pack,
      Quadratic.join,skewOf,flowU,Mixed.transport,nxt,prv,diag,pairing,axial,ha,hb,hc] <;>
    ring


end Gromov.Curved.Conormal.Orbit
end
