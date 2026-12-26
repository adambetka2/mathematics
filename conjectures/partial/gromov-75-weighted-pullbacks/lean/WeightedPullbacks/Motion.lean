module

public import WeightedPullbacks.Hessians
public import Gromov.Reverse

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

abbrev Maps (n d : ℕ) := Jet n (Fin d) ℝ

abbrev Flux (n d : ℕ) := Fin d → Fin n → Scalar n ℝ

def directions (z : Maps n d) : Flux n d := fun r i => delta i (z r)

def top (z : Flux n d) : Columns n d := fun r i => z r i 0

lemma top_directions (z : Maps n d) : top (directions z) = gradient z := by
  ext
  simp [top,directions,gradient,delta]

def move (z : Flux n d) (v : Maps n d) (i : Fin n) (b : MI n) : ℝ :=
  ∑ r, times (z r i) (v r) b

def bend (z v : Maps n d) (t : SymSlotP n 2) (b : MI n) : ℝ :=
  ∑ r, times (delta (repT t 0) (delta (repT t 1) (z r))) (v r) b

def gram (z : Maps n d) (r : Fin d) (t : SymSlotP n 2) :=
  times (delta (repT t 0) (z r)) (delta (repT t 1) (z r))

def shift (z v : Maps n d) (r : Fin d) (t : SymSlotP n 2) (b : MI n) :=
  times (delta (repT t 0) (v r)) (delta (repT t 1) (z r)) b +
  times (delta (repT t 0) (z r)) (delta (repT t 1) (v r)) b

def edit (w : Maps n a) (o : Option (Fin a)) : Scalar n ℝ := o.elim 0 w

def vary (c : Assignment a d) (z : Maps n d) (w : Maps n a) (v : Maps n d)
    (t : SymSlotP n 2) (b : MI n) : ℝ :=
  ∑ r, (times (gram z r t) (edit w (c r)) b + shift z v r t b)

lemma variation (c : Assignment a d) (z : Maps n d) (w : Maps n a) (v : Maps n d)
    (t : SymSlotP n 2) (b : MI n) :
    vary c z w v t b =
      (∑ r, times (gram z r t) (edit w (c r)) b) +
      (move (directions z) v (repT t 1) (b + unitMI (repT t 0)) +
       move (directions z) v (repT t 0) (b + unitMI (repT t 1))) - 2 * bend z v t b := by
  unfold vary move directions bend
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [times_next, times_next _ _ b (repT t 1),delta_comm (repT t 1) (repT t 0),shift,
    times_symm (delta (repT t 0) (v r))]
  ring

def impulse (a : MI n) (v : Vec d) : Maps n d :=
  fun r b => if b = a then v r else 0

def Low (v : Maps n d) (k : ℕ) : Prop := ∀ r b, deg b < k → v r b = 0

lemma low_impulse (a : MI n) (v : Vec d) : Low (impulse a v) (deg a) := by
  intro r b h
  simp [impulse,ne_of_apply_ne deg h.ne]

lemma move_low {v : Maps n d} (z : Flux n d) {m : ℕ} (h : Low v m) (i : Fin n)
    (b : MI n) (hb : deg b ≤ m) :
    move z v i b = project (top z) (fun r => v r b) i := by
  unfold move
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [times_principal _ _ b (fun e he => h r e (he.trans_le hb))]
  rfl

lemma move_impulse (z : Flux n d) (a : MI n) (v : Vec d)
    (h : project (top z) v = 0) (i : Fin n) (b : MI n) (hb : deg b ≤ deg a) :
    move z (impulse a v) i b = 0 := by
  rw [move_low z (low_impulse a v) i b hb]
  by_cases he : b = a
  · simpa [he, impulse] using congrFun h i
  · simp [impulse,he,project]

lemma move_add (z : Flux n d) (v u : Maps n d) (i : Fin n) (b : MI n) :
    move z (v+u) i b = move z v i b + move z u i b := by
  simp only [move,Pi.add_apply, times_add, Finset.sum_add_distrib]

lemma move_prescribe (z : Flux n d) (hq : Function.Surjective (project (top z)))
    (a : MI n) (v : Vec d) (hv : project (top z) v = 0)
    (f : MI n → Vec n) (hf : ∀ b, deg b ≤ deg a → f b = 0) :
    ∃ V : Maps n d,
      (∀ r b, deg b ≤ deg a → V r b = impulse a v r b) ∧
      ∀ i b, deg b ≤ deg a + 1 → move z V i b = f b i := by
  choose L hL using hq
  let u : Maps n d := fun r b => if deg b ≤ deg a then 0 else
    L (f b - fun i => move z (impulse a v) i b) r
  have hl : Low u (deg a + 1) := fun r b hb => by simp [u, show deg b ≤ deg a by omega]
  refine ⟨impulse a v + u, fun r b h => by simp [u,h], ?_⟩
  intro i b hb
  rw [move_add,move_low z hl i b hb]
  by_cases he : deg b ≤ deg a
  · simp [move_impulse z a v hv i b he,hf b he,u,he,project]
  · have hh := congrFun (hL (f b - fun i => move z (impulse a v) i b)) i
    simp only [u, he, ↓reduceIte,hh,Pi.sub_apply]
    ring

end Wave3.Pullbacks.Frame
end
