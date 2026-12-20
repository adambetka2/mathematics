module
public import wave3.homotopy_classes.clear
public import wave3.homotopy_classes.calculus
public import wave3.free_tori.two
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open scoped ContDiff

def order2 : Fin 5 → Slot (Fin 2) :=
  ![.inl 0,.inl 1,.inr (0,0),.inr (0,1),.inr (1,1)]

namespace Two
open HigherFreeness HigherFreeness.Low HigherFreeness.Seven HigherFreeness.Certifier
open FreeTori.Two

lemma frame_eq (x : Space (Fin 2)) : frame order2 F x = A data2 (x 0) (x 1) := by
  ext i j
  have sm (i) := (row_ok data2 i).smooth
  fin_cases j
  · change D (F i) 0 x = jet (Low.row data2 i) 1 0 (x 0) (x 1)
    rw [F,dx (sm i)]; simp [jet,coords]
  · change D (F i) 1 x = jet (Low.row data2 i) 0 1 (x 0) (x 1)
    rw [F,dy (sm i)]; simp [jet,coords]
  · change D (D (F i) 0) 0 x = jet (Low.row data2 i) 2 0 (x 0) (x 1)
    rw [F,dx (sm i),dx (sx (sm i))]; simp [jet,coords,iteratedDeriv_succ]
  · change D (D (F i) 1) 0 x = jet (Low.row data2 i) 1 1 (x 0) (x 1)
    rw [F,dy (sm i),dx (sy (sm i))]; simp [jet,coords]
  · change D (D (F i) 1) 1 x = jet (Low.row data2 i) 0 2 (x 0) (x 1)
    rw [F,dy (sm i),dy (sy (sm i))]; simp [jet,coords,iteratedDeriv_succ]

def loop (y : ℝ) := A data2 0 y

lemma circuit : Circuit loop := by
  have hp (i j : Fin 5) : Periodic (fun x => frame order2 F x i j) := by
    change Periodic (fun x => entry (F i) x (order2 j))
    rcases order2 j with k|⟨k,l⟩
    · exact (two_free.regular i).first k
    · exact ((two_free.regular i).first l).first k
  have he (t : ℝ) : loop t = frame order2 F ![0,t] := by rw [frame_eq]; rfl
  refine ⟨fun i j => ?_,fun t => ?_,fun t => nonsingular data2 pairs2 det2 _ _⟩
  · simp_rw [he]
    apply (hp i j).smooth.comp (f := fun t : ℝ => ![0,t])
    apply contDiff_pi.mpr
    intro k
    fin_cases k <;> simp <;> fun_prop
  · ext i j
    have hh : (![0,t+2*π] : Space (Fin 2)) = ![0,t] + (2*π) • e (1 : Fin 2) := by
      funext k; fin_cases k <;> simp [e]
    rw [he,he,hh]
    exact (hp i j).period 1 _

lemma pair {a b : Fin 5} (n : ℤ)
    (ha : data2.freq a = (n,0)) (hb : data2.freq b = (n,0))
    (h : ∀ l, data2.amp b l = prod (0,-1) (data2.amp a l)) (x y : ℝ) (j : Fin 5) :
    A data2 x y a j = cos (n*x) * loop y a j - sin (n*x) * loop y b j ∧
    A data2 x y b j = sin (n*x) * loop y a j + cos (n*x) * loop y b j := by
  have he : signal (term data2 b j) y = val (0,-1) * signal (term data2 a j) y := by
    unfold signal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Low.term,ha,hb,h,value_mul]; ring
  unfold loop
  simp only [actual,ha,hb,he]
  generalize signal (term data2 a j) y = w
  rw [show angle (n,0) x y = n*x by simp [angle],show angle (n,0) 0 y = 0 by simp [angle]]
  generalize (n:ℝ)*x = t
  simp [phase,val,Complex.mul_re,Complex.mul_im]

lemma factor (x : Space (Fin 2)) :
    frame order2 F x = rot 0 1 (x 0) * (rot 2 3 (2*x 0) * loop (x 1)) := by
  rw [frame_eq]
  ext i j
  have he := pair (a := 0) (b := 1) 1 rfl rfl (by decide) (x 0) (x 1) j
  have hg := pair (a := 2) (b := 3) 2 rfl rfl (by decide) (x 0) (x 1) j
  have hf : A data2 (x 0) (x 1) 4 j = loop (x 1) 4 j := by
    unfold loop
    rw [actual,actual,show data2.freq 4 = (0,0) by rfl]
    simp [angle]
  norm_num at he hg
  fin_cases i <;> norm_num [rot,givens_apply]
  · exact he.1
  · exact he.2
  · exact hg.1
  · exact hg.2
  · exact hf
end Two
end Wave3.Classes
