module

public import WeightedPullbacks.Motion

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

def priority (l : Fin n) (b : MI n) : ℕ ×ₗ ℕ := toLex (deg b,b l)

lemma prior {l : Fin n} {b α : MI n} (h : priority l b ≤ priority l α) :
    deg b < deg α ∨ deg b = deg α ∧ b l ≤ α l := by
  exact Prod.Lex.le_iff.mp h

lemma distinguish {l : Fin n} {b α : MI n} (h : priority l b ≤ priority l α) (j : Fin n) :
    b + unitMI j = α + unitMI l ↔ b = α ∧ j = l := by
  constructor
  · intro he
    have hd := congrArg deg he
    rw [deg_step,deg_step] at hd
    have hu := prior h
    have hv := congrFun he l
    have hj : j = l := by
      by_contra hn
      simp [unitMI, Ne.symm hn] at hv
      omega
    subst j
    exact ⟨add_right_cancel he,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma weight_pulse (c : Assignment a d) (z : Maps n d) (w : Vec a)
    (α b : MI n) (hb : deg b ≤ deg α) (t : SymSlotP n 2) :
    (∑ r, times (gram z r t) (edit (impulse α w) (c r)) b) =
      if b = α then (∑ r, coeff w (c r) • square (gradient z r)) t else 0 := by
  have he (r : Fin d) : edit (impulse α w) (c r) = fun e =>
      if e = α then coeff w (c r) else 0 := by
    funext e
    cases c r <;> simp [edit,impulse,coeff]
  have ht (r : Fin d) : times (gram z r t) (edit (impulse α w) (c r)) b =
      gram z r t 0 * (if b = α then coeff w (c r) else 0) := by
    rw [he,times_principal _ _ b]
    intro e hh
    simp [ne_of_apply_ne deg (hh.trans_le hb).ne]
  simp_rw [ht]
  split_ifs
  · simp [gram,delta, Finset.sum_apply,square,gradient,mul_comm]
  · simp

lemma bend_pulse (z V : Maps n d) (α b : MI n) (v : Vec d)
    (h : ∀ r e, deg e ≤ deg α → V r e = impulse α v r e)
    (hb : deg b ≤ deg α) (t : SymSlotP n 2) :
    bend z V t b = if b = α then (∑ r, v r • second z r) t else 0 := by
  have ht (r : Fin d) : times (delta (repT t 0) (delta (repT t 1) (z r))) (V r) b =
      second z r t * impulse α v r b := by
    rw [times_principal _ _ b, h r b hb]
    · simp [second,orderTwo,delta]
    intro e he
    rw [h r e (he.le.trans hb)]
    exact low_impulse α v r e (he.trans_le hb)
  unfold bend
  simp_rw [ht]
  split_ifs with hba <;> simp [impulse,hba,Finset.sum_apply,mul_comm]

lemma pulse {c : Assignment a d} {l : Fin n} {z : Maps n d}
    (h : Rich c l z) (α : MI n) (g : Form n) :
    ∃ (W : Maps n a) (V : Maps n d), ∀ b : MI n, priority l b ≤ priority l α →
      ∀ t, vary c z W V t b = if b = α then g t else 0 := by
  obtain ⟨p,w,v,hv,he⟩ := h.fill g
  let f : MI n → Vec n := fun b => if b = α + unitMI l then p else 0
  have hf (b : MI n) (hb : deg b ≤ deg α) : f b = 0 := by
    have hne : b ≠ α + unitMI l := by
      intro hba
      rw [hba,deg_step] at hb
      omega
    simp [f,hne]
  obtain ⟨V,hV,hm⟩ := move_prescribe (directions z) (by rw [top_directions]; exact h.onto) α v
    (by rw [top_directions]; exact hv) f hf
  refine ⟨impulse α w,V,fun b hb t => ?_⟩
  have hdeg : deg b ≤ deg α := by have := prior hb; omega
  have hle (j : Fin n) : deg (b + unitMI j) ≤ deg α + 1 := by rw [deg_step]; omega
  rw [variation,weight_pulse c z w α b hdeg, bend_pulse z V α b v hV hdeg,
    hm _ _ (hle _),hm _ _ (hle _)]
  have he' := congrFun he t
  rw [planes_apply,Pi.add_apply,Pi.add_apply,Pi.smul_apply, smul_eq_mul] at he'
  have hf' (i j : Fin n) : f (b + unitMI j) i =
      if b = α ∧ j = l then p i else 0 := by simp [f,distinguish hb,ite_apply]
  rw [hf',hf']
  by_cases hba : b = α
  · simp only [hba, ↓reduceIte,true_and]
    change _ + leading l p t - _ = _
    linarith
  · simp [hba]

end Wave3.Pullbacks.Frame
end
