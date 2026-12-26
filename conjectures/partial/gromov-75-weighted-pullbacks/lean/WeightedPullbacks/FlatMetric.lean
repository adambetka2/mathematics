module

public import WeightedPullbacks.CubicJet

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

def vectors (z : Maps n d) (b : MI n) : Vec d := fun r => z r b

def baseMetric (U : Columns n d) : Form n := ∑ r, square (U r)

lemma unweighted (c : Assignment a d) (z : Maps n d) (t : SymSlotP n 2) (b : MI n) :
    rows c (squaredJet (initial n a)) z t b = ∑ r, gram z r t b := by
  refine Finset.sum_congr rfl fun r _ => ?_
  cases h : c r with
  | none => rfl
  | some i =>
    have he : squaredJet (initial n a) i = oneJet := funext (mul_oneJet _)
    change times (squaredJet (initial n a) i) (gram z r t) b = _
    rw [he, mul_oneJet]

lemma metric_zero (c : Assignment a d) (z : Maps n d) (t : SymSlotP n 2) :
    rows c (squaredJet (initial n a)) z t 0 = baseMetric (gradient z) t := by
  simp [unweighted,gram,gradient,delta,baseMetric,square,Finset.sum_apply]

variable {U : Columns n d} {B : Shape n d} {z : Maps n d}

lemma Level.second_at (h : Level U B z) (i j : Fin n) :
    vectors z (unitMI i + unitMI j) = B (slotOf i j) := by
  rw [← pair_eq]
  exact funext (h.second _)

lemma Level.column (h : Level U B z) (i : Fin n) (v : Vec d) :
    vectors z (unitMI i) ⬝ᵥ v = project U v i := by
  rw [← h.first]
  rfl

lemma Level.first_metric (h : Level U B z) (hB : Gauss (project U).ker B)
    (t : SymSlotP n 2) (k : Fin n) :
    ∑ r, gram z r t (unitMI k) = 0 := by
  let i := repT t 0
  let j := repT t 1
  have he : (∑ r, gram z r t (unitMI k)) =
      vectors z (unitMI k + unitMI i) ⬝ᵥ vectors z (unitMI j) +
      vectors z (unitMI i) ⬝ᵥ vectors z (unitMI k + unitMI j) := by
    rw [← zero_add (unitMI k)]
    simp only [gram,times_next,times_zero]
    simp only [delta,zero_add,i,j,Finset.sum_add_distrib]
    rfl
  have hn (s : SymSlotP n 2) : project U (B s) = 0 := hB.normal s
  rw [he,dotProduct_comm (vectors z (unitMI k + unitMI i)),h.column,h.column,
    h.second_at,h.second_at,hn,hn]
  simp

lemma Level.second_metric (h : Level U B z) (hB : Gauss (project U).ker B)
    (t : SymSlotP n 2) (k l : Fin n) :
    ∑ r, gram z r t (unitMI k + unitMI l) = 0 := by
  let i := repT t 0
  let j := repT t 1
  have he : (∑ r, gram z r t (unitMI k + unitMI l)) =
      (vectors z (unitMI k + unitMI l + unitMI i) ⬝ᵥ vectors z (unitMI j) +
       vectors z (unitMI l + unitMI i) ⬝ᵥ vectors z (unitMI k + unitMI j)) +
      (vectors z (unitMI k + unitMI i) ⬝ᵥ vectors z (unitMI l + unitMI j) +
       vectors z (unitMI i) ⬝ᵥ vectors z (unitMI k + unitMI l + unitMI j)) := by
    simp only [gram,times_next]
    have hn (x y : Scalar n ℝ) : times x y (unitMI k) =
        x (unitMI k) * y 0 + x 0 * y (unitMI k) := by
      rw [←zero_add (unitMI k),times_next,times_zero,times_zero]
      simp [delta]
    simp only [hn,delta,zero_add,i,j,Finset.sum_add_distrib]
    rfl
  have ht (x y v : Fin n) : project U (vectors z (unitMI x + unitMI y + unitMI v)) =
      compensate B x y v := h.third x y v
  rw [he,dotProduct_comm (vectors z (unitMI k + unitMI l + unitMI i)),h.column,h.column,
    h.second_at,h.second_at,h.second_at,h.second_at,ht,ht]
  simp only [compensate]
  rw [hB.commute k l i j,hB.commute k l j i,dotProduct_comm (B (slotOf k j))]
  ring

lemma Level.flat (h : Level U B z) (hB : Gauss (project U).ker B) (c : Assignment a d)
    (t : SymSlotP n 2) (b : MI n) (hb : deg b ≤ 2) :
    rows c (squaredJet (initial n a)) z t b =
      if b = 0 then baseMetric U t else 0 := by
  rw [unweighted]
  induction b using mi_induction with
  | base =>
    rw [← unweighted c,metric_zero,h.first]
    simp
  | step b i _ =>
    rw [deg_step] at hb
    have hn : b + unitMI i ≠ 0 := by
      intro he
      have hh := congrFun he i
      simp [unitMI] at hh
    rw [ite_eq_right_iff.mpr (fun he => (hn he).elim)]
    induction b using mi_induction with
    | base => rw [zero_add]; exact h.first_metric hB _ _
    | step b j _ =>
      have he : b = 0 := by
        rw [deg_step] at hb
        funext v
        have hv : b v ≤ deg b := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
        change b v = 0
        omega
      rw [he,zero_add]
      exact h.second_metric hB _ _ _

lemma flat_rich (l : Fin n) (c : Assignment a d) (hc : Used c) (h : symDim n 2 ≤ a+d) :
    ∃ z : Maps n d, Rich c l z ∧ ∀ t b, deg b ≤ 2 →
      rows c (squaredJet (initial n a)) z t b =
        if b = 0 then baseMetric (gradient z) t else 0 := by
  obtain ⟨U,B,hu,hB,ht⟩ := shapes l c hc h
  obtain ⟨z,hz⟩ := level hB hu
  refine ⟨z, rich_of_shapes (by rw [hz.first]; exact hu) hz.second (by rw [hz.first]; exact ht),
    fun t b hb => ?_⟩
  rw [hz.first]
  exact hz.flat hB c _ _ hb

end Wave3.Pullbacks.Frame
end
