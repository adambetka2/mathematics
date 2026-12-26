module

public import JetDimension.QuotientJets
public import JetDimension.Pattern

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {j : ℕ} {a b : MI n} {z : Jet n (Fin q) ℝ}

@[simp] lemma unit_degree (i : Fin n) : deg (unitMI i) = 1 := by simp [deg,unitMI]

@[simp] lemma zero_degree : deg (0 : MI n) = 0 := by simp [deg]

lemma entry_le (a : MI n) (i : Fin n) : a i ≤ deg a :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

lemma deg_null (ha : deg a = 0) : a = 0 :=
  funext fun i => Nat.eq_zero_of_le_zero ((entry_le a i).trans_eq ha)

lemma peel (ha : 0 < deg a) : ∃ (i : Fin n) (c : MI n), a = c + unitMI i := by
  induction a using mi_induction with
  | base => simp at ha
  | step a i _ => exact ⟨i,a,rfl⟩

lemma make_slot {a : MI n} (ha : deg a = d) : ∃ s : SymSlotP n d, indices (repT s) = a := by
  obtain ⟨l,hl⟩ := word_exists a
  have he : indices l.get = a := by
    funext i
    rw [indices,List.ofFn_get,hl]
  have hd : l.length = d := by rw [← deg_indices l.get,he,ha]
  rw [← hd]
  refine ⟨symOfTuple l.get,?_⟩
  have hs : List.Perm (List.ofFn (repT (symOfTuple l.get))) (List.ofFn l.get) :=
    Multiset.coe_eq_coe.mp (congrArg Subtype.val (symOfTuple_repT _))
  exact (funext fun i => hs.count_eq i).trans he

@[simp] lemma deg_key (s : Steps n j) : deg (key s) = s.1.val+1 := deg_indices _

lemma key_inj : Function.Injective (key (n := n) (j := j)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  have hd := congrArg deg he
  simp only [deg_key] at hd
  have h : i = j := Fin.ext (by omega)
  subst j
  exact congrArg (Sigma.mk i) (tuple_inj he)

lemma embed_key (ha : 0 < deg a) (hb : deg a ≤ j) : ∃ s : Steps n j, key s = a := by
  obtain ⟨t,ht⟩ := make_slot (a := a) (show deg a = deg a - 1 + 1 by omega)
  exact ⟨⟨⟨deg a - 1,by omega⟩,t⟩,ht⟩

lemma independent.mono (h : independent j z) (le : d ≤ j) : independent d z := by
  choose e he using fun s : Steps n d =>
    embed_key (j := j) (a := key s) (by simp) (by rw [deg_key]; exact s.1.isLt.trans_le le)
  have he' : Function.Injective e := fun a b heq =>
    key_inj (by rw [← he,heq,he])
  have hv := (show LinearIndependent ℝ (fun i : Steps n j => vector z (key i)) from h).comp e he'
  simpa only [independent,Function.comp_def,he] using hv

lemma independent_zero (z : Jet n (Fin q) ℝ) : independent 0 z :=
  linearIndependent_empty_type

lemma steps_le (hn : 0 < n) (j : ℕ) : Fintype.card (Steps n j) ≤ count n j := by
  unfold Steps count
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro i _
  rw [symSlotP_card]
  exact symDim_mono hn (by omega)

lemma make_label {a : MI n} (h : deg a = 2*d) (hd : 0 < d) (hdm : d ≤ m) :
    ∃ t : Labels n m, t.1.val+1 = d ∧ (allPattern n m).power t = a := by
  obtain ⟨t,ht⟩ := make_slot (a := a)
    (show deg a = d - 1 + 1 + (d - 1 + 1) by omega)
  exact ⟨⟨⟨d - 1,by omega⟩,t⟩,by simp [Nat.sub_add_cancel hd],ht⟩

end Wave3.JetDimension.Graded
end
