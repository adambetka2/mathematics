module

public import gromov.curved.pencil.words

@[expose] public section

/-! Rank-one states invisible to the entire minor action whenever three row combinations pair to zero. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
namespace Barrier
variable {K : Type} [Field K] {Ω : Form K} {x y : K} {v w : I → K}

def e : Cut → I := ![0,2,4]
def o : Cut → I := ![1,3,5]

def restrict (Ω : Form K) (x y : K) (i j : Cut) : K :=
  x * (x * Ω (e i) (e j) + y * Ω (e i) (o j)) +
  y * (x * Ω (o i) (e j) + y * Ω (o i) (o j))

def Isotropic (Ω : Form K) (x y : K) := ∀ i j, restrict Ω x y i j = 0

def Line (x y : K) (v : I → K) :=
  ∀ i : Cut, x * v (e i) + y * v (o i) = 0

def act (Ω : Form K) (k : Cut) (v : I → K) (a : I) :=
  Ω (left k).1 a * v (left k).2 + Ω (left k).2 a * v (left k).1 -
  Ω (right k).1 a * v (right k).2 - Ω (right k).2 a * v (right k).1

lemma Line.coords (hv : Line x y v) (hn : x ≠ 0 ∨ y ≠ 0) (i : Cut) :
    ∃ a, v (e i) = y*a ∧ v (o i) = -x*a := by
  have he := hv i
  rcases hn with hx|hy
  · refine ⟨-(v (o i) / x),?_,?_⟩
    · field_simp
      linear_combination he
    field_simp
  refine ⟨v (e i) / y,?_,?_⟩
  · field_simp
  field_simp
  linear_combination he

lemma rows (k : Cut) : ∃ i j, left k = (e i,o j) ∧ right k = (o i,e j) := by
  fin_cases k
  · exact ⟨0,1,rfl,rfl⟩
  · exact ⟨0,2,rfl,rfl⟩
  exact ⟨1,2,rfl,rfl⟩

lemma Line.stable (hv : Line x y v) (hn : x ≠ 0 ∨ y ≠ 0) (hi : Isotropic Ω x y) (k : Cut) :
    Line x y (act Ω k v) := by
  intro r
  obtain ⟨i,j,hl,hr⟩ := rows k
  obtain ⟨a,ha,ha'⟩ := hv.coords hn i
  obtain ⟨b,hb,hb'⟩ := hv.coords hn j
  simp only [act,hl,hr,ha,ha',hb,hb']
  have h1 := hi i r
  have h2 := hi j r
  unfold restrict at h1 h2
  linear_combination -b * h1 + a * h2

def pair (v w : I → K) : State K := fun a => v a.1 * w a.2

lemma step_pair (Ω : Form K) (k : Cut) (v w : I → K) :
    step Ω k (pair v w) = pair (act Ω k v) w + pair v (act Ω k w) := by
  funext j
  simp only [step,part,pair,act,Pi.add_apply]
  ring

lemma step_add (Ω : Form K) (k : Cut) (a b : State K) :
    step Ω k (a+b) = step Ω k a + step Ω k b := by
  funext j
  simp only [step,part,Pi.add_apply]
  ring

lemma unobserved (hi : Isotropic Ω x y) (hn : x ≠ 0 ∨ y ≠ 0) (l : List Cut)
    (k : Cut) (hv : Line x y v) (hw : Line x y w) :
    eval (run Ω (pair v w) l) k = 0 := by
  induction l using List.reverseRecOn generalizing v w with
  | nil =>
    obtain ⟨i,j,hl,hr⟩ := rows k
    obtain ⟨a,ha,ha'⟩ := hv.coords hn i
    obtain ⟨b,hb,hb'⟩ := hw.coords hn j
    simp only [run,eval,hl,hr,pair,ha,ha',hb,hb']
    ring
  | append_singleton l a ih =>
    have hrun (z : State K) : run Ω z (l ++ [a]) = run Ω (step Ω a z) l := by
      clear ih
      induction l with
      | nil => rfl
      | cons i l hl => exact congrArg (step Ω i) hl
    have hadd (s t : State K) : run Ω (s+t) l = run Ω s l + run Ω t l := by
      clear ih hrun
      induction l with
      | nil => rfl
      | cons i l hl => rw [run,hl,step_add,run,run]
    rw [hrun,step_pair,hadd]
    exact (show ∀ u v : State K, eval u k = 0 → eval v k = 0 → eval (u+v) k = 0 by
      intro u v hu hv
      simp only [eval,Pi.add_apply] at *
      rw [sub_eq_zero.mp hu,sub_eq_zero.mp hv,sub_self]) _ _
      (ih (hv.stable hn hi a) hw) (ih hv (hw.stable hn hi a))

theorem blind (hi : Isotropic Ω x y) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ v : I → K, product v ≠ 0 ∧ Silent Ω (product v) := by
  let v : I → K := ![y,-x,y,-x,y,-x]
  have hv : Line x y v := by
    intro i
    fin_cases i <;> simp [e,o,v] <;> ring
  refine ⟨v,?_,fun i j => mul_comm _ _,fun l k => unobserved hi hn l k hv hv⟩
  intro hz
  rcases hn with hx|hy
  · have hh := congrFun hz (1,1)
    exact hx (by simpa [product,v] using hh)
  have hh := congrFun hz (0,0)
  exact hy (by simpa [product,v] using hh)

end Barrier

end Gromov.Curved.Conormal.Pencil
end
