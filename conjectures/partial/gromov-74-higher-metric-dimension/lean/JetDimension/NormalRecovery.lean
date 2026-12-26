module

public import JetDimension.PositiveGram
public import JetDimension.TriangularChange

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {N j : ℕ} {z w : Jet n (Fin q) ℝ}

lemma raw_recovery (h : ∀ (t : Labels n m) (c : MI n), t.1.val+1 < j →
    2*(t.1.val+1)+deg c ≤ N → corrected z t c = corrected w t c) : RawSame m j N z w := by
  induction j with
  | zero => intro t c hl; omega
  | succ j ih =>
    have H := ih fun t c hl => h t c (by omega)
    intro t c hl hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hh | hh
    · exact H t c hh hc
    · have hp := h t c hl hc
      unfold corrected at hp
      rw [change_eq (t := t) (N := N) (by rwa [hh]) c hc] at hp
      exact sub_left_inj.mp hp

variable {R : Type} [Fintype R]

def increment (d m k : ℕ) (U : R → Vec n) : Rows n k m := fun i =>
  if i.1.1.val = d ∧ coord i.2 = 0 then ∑ r, wave (U r) ((allPattern n m).power i.1)
  else 0

def Change (d m : ℕ) (U : R → Vec n) (s : ℝ) (z w : Jet n (Fin q) ℝ) :=
  ∀ (t : Labels n m) (c : MI n), t.1.val ≤ d → 2*(t.1.val+1)+deg c ≤ 2*(d+1) →
    corrected z t c - corrected w t c =
      s * (if t.1.val = d ∧ c = 0 then ∑ r, wave (U r) ((allPattern n m).power t) else 0)

variable {U : R → Vec n} {s : ℝ}

lemma Change.same (h : Change d m U s z w) :
    RawSame m (d+1) (2*(d+1)) z w := by
  apply raw_recovery
  intro t c hl hc
  have hh := h t c (by omega) hc
  simp only [show t.1.val ≠ d by omega,false_and,ite_false,mul_zero,sub_eq_zero] at hh
  exact hh

lemma Change.gram (h : Change d m U s z w) (hm : d < m)
    (i j : Steps n (d+1)) :
    inner ℝ (vector z (key i)) (vector z (key j)) -
      inner ℝ (vector w (key i)) (vector w (key j)) =
      s * ∑ r, active i * wave (U r) (key i) * (active j * wave (U r) (key j)) := by
  rw [← mixed_zero,← mixed_zero]
  have hi := deg_key i
  have hj := deg_key j
  by_cases hh : deg (key i) = d+1 ∧ deg (key j) = d+1
  · obtain ⟨t,ht,ht'⟩ := make_label (m := m) (a := key i+key j)
      (show deg (key i + key j) = 2*(d+1) by rw [deg_add]; omega) (by omega) hm
    have hc : 2*(d+1)+deg (0 : MI n) ≤ 2*(d+1) := by simp
    have he := h t 0 (by omega) (by omega)
    have hc' := change_eq (t := t) (z := z) (w := w) (N := 2*(d+1)) (by rw [ht]; exact h.same)
      0 (by omega)
    simp only [corrected,hc',sub_sub_sub_cancel_right,show t.1.val = d by omega,
      true_and,ite_true,ht',wave_add] at he
    rw [← gap.eq_def,h.same.top hm hc hh.1 hh.2 t ht ht'.symm]
    simpa only [active,hh.1,hh.2,ite_true,one_mul] using he
  · have hs := h.same.recover (by omega) (key i) (key j) 0 (by omega) (by omega)
      (by omega) (by simp; omega)
    rw [hs,sub_self]
    rcases not_and_or.mp hh with hl | hr
    · simp [active,show i.1.val ≠ d by omega]
    · simp [active,show j.1.val ≠ d by omega]

lemma Change.force (h : Change d m U s z w) (hm : d < m) (hs : 0 < s)
    (hu : Submodule.span ℝ (Set.range fun r i => wave (U r) (key (j := d+1) i)) = ⊤)
    (hz : independent d z) : independent (d+1) z :=
  independent_next hz (gram_force _ _ _ hu active hs (h.gram hm))

end Wave3.JetDimension.Graded
end
