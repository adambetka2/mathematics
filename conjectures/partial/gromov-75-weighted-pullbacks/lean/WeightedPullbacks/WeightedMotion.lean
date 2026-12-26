module

public import WeightedPullbacks.JetProducts
public import WeightedPullbacks.FlatMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

def root (w : Maps n a) (o : Option (Fin a)) : Scalar n ℝ := o.elim oneJet w

def flux (c : Assignment a d) (w : Maps n a) (z : Maps n d) : Flux n d :=
  fun r i => times (times (root w (c r)) (root w (c r))) (delta i (z r))

def drift (Z : Flux n d) (r : Fin d) (t : SymSlotP n 2) : Scalar n ℝ :=
  delta (repT t 0) (Z r (repT t 1)) + delta (repT t 1) (Z r (repT t 0))

def changeForm (c : Assignment a d) (w : Maps n a) (z : Maps n d) (x : Vec a)
    (t : SymSlotP n 2) : ℝ :=
  ∑ r, 2 * root w (c r) 0 * coeff x (c r) * gram z r t 0

def shapeForm (Z : Flux n d) (v : Vec d) (t : SymSlotP n 2) : ℝ :=
  ∑ r, drift Z r t 0 * v r

lemma root_add (w W : Maps n a) (o : Option (Fin a)) :
    root (w+W) o = root w o + edit W o := by
  cases o <;> simp [root,edit]

lemma square_term (w : Maps n a) (o : Option (Fin a)) (x : Scalar n ℝ) :
    term (squaredJet w) o x = times (times (root w o) (root w o)) x := by
  cases o with
  | none =>
    have h : times (oneJet : Scalar n ℝ) oneJet = oneJet := funext (mul_oneJet _)
    change x = times (times oneJet oneJet) x
    rw [h]
    exact (funext (mul_oneJet x)).symm
  | some i => rfl

lemma low_edit {W : Maps n a} {m : ℕ} (h : Low W m) (o : Option (Fin a)) (b : MI n)
    (hb : deg b < m) : edit W o b = 0 := by
  cases o with
  | none => rfl
  | some i => exact h i b hb

lemma edit_eval (W : Maps n a) (o : Option (Fin a)) (b : MI n) :
    edit W o b = coeff (vectors W b) o := by cases o <;> rfl

lemma gram_plus {V : Maps n d} {m : ℕ} (h : Low V m) (hm : 3 ≤ m)
    (z : Maps n d) (r : Fin d) (t : SymSlotP n 2) : gram (z+V) r t 0 = gram z r t 0 := by
  have hh (i : Fin n) : V r (unitMI i) = 0 := h r _ (by simp [deg,unitMI]; omega)
  simp [gram,delta,hh]

lemma row_expansion (c : Assignment a d) (w : Maps n a) (z : Maps n d)
    {W : Maps n a} {V : Maps n d} {m : ℕ} (hw : Low W m) (hz : Low V m) (hm : 3 ≤ m)
    (t : SymSlotP n 2) (b : MI n) (hb : deg b ≤ m) (r : Fin d) :
    term (squaredJet (w+W)) (c r) (gram (z+V) r t) b =
      term (squaredJet w) (c r) (gram z r t) b +
      2 * root w (c r) 0 * coeff (vectors W b) (c r) * gram z r t 0 +
      (times (flux c w z r (repT t 1)) (V r) (b+unitMI (repT t 0)) +
       times (flux c w z r (repT t 0)) (V r) (b+unitMI (repT t 1))) -
      times (drift (flux c w z) r t) (V r) b := by
  rw [square_term,root_add,change_unit _ _ _ m (by omega) (low_edit hw _) b hb,
    gram_plus hz hm,edit_eval,square_term]
  have low (i : Fin n) (e : MI n) (he : deg e + 1 < m) : delta i (V r) e = 0 :=
    hz r _ (by rw [deg_step]; exact he)
  have he (i : Fin n) : delta i ((z+V) r) = delta i (z r) + delta i (V r) := rfl
  unfold gram
  rw [he,he,change_product _ _ _ _ _ m hm (low _) (low _) b hb,
    times_next _ _ b (repT t 0),times_next _ _ b (repT t 1),drift,times_add_left]
  unfold flux
  ring

lemma expansion (c : Assignment a d) (w : Maps n a) (z : Maps n d)
    {W : Maps n a} {V : Maps n d} {m : ℕ} (hw : Low W m) (hz : Low V m) (hm : 3 ≤ m)
    (t : SymSlotP n 2) (b : MI n) (hb : deg b ≤ m) :
    rows c (squaredJet (w+W)) (z+V) t b =
      rows c (squaredJet w) z t b + changeForm c w z (vectors W b) t +
      (move (flux c w z) V (repT t 1) (b+unitMI (repT t 0)) +
       move (flux c w z) V (repT t 0) (b+unitMI (repT t 1))) -
      shapeForm (flux c w z) (vectors V b) t := by
  unfold rows changeForm move shapeForm
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := row_expansion c w z hw hz hm t b hb r
  rw [times_principal (drift _ _ _) _ b (fun e he => hz r e (he.trans_le hb))] at h
  exact h

end Wave3.Pullbacks.Frame
end
