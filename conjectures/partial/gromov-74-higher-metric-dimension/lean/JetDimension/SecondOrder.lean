module

public import JetDimension.SmoothJets

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

def two (x y : Fin n) : MI n := unitMI x + unitMI y

def splitPair (I : Fin 4 → Fin n) : MI n × MI n :=
  (two (I 0) (I 1),two (I 2) (I 3))

def second : Rows n → Splits n
  | .inl t => [(unitMI (repT t 0),unitMI (repT t 1))]
  | .inr t =>
    let I := repT t
    [splitPair I,splitPair ![I 0,I 2,I 1,I 3],splitPair ![I 0,I 3,I 1,I 2]]

def address : Rows n → MI n
  | .inl t => indices (repT t)
  | .inr t => indices (repT t)

lemma address_inj : Function.Injective (@address n) := by
  rintro (s|s) (t|t) h <;> simp only [address] at h
  · exact congrArg Sum.inl (tuple_inj h)
  · have hh := congrArg deg h; simp [deg_indices] at hh
  · have hh := congrArg deg h; simp [deg_indices] at hh
  · exact congrArg Sum.inr (tuple_inj h)

lemma indices_cons (u : Fin (d+1) → Fin n) :
    indices u = unitMI (u 0) + indices (u ∘ Fin.succ) := by
  funext i
  simp only [indices,List.ofFn_succ,List.count_cons,Pi.add_apply,unitMI,Function.comp_def]
  by_cases h : i = u 0
  · simp [h,add_comm]
  · simp [h, Ne.symm h]

lemma indices_two (u : Fin 2 → Fin n) : indices u = two (u 0) (u 1) := by
  rw [indices_cons,indices_cons,show indices ((u ∘ Fin.succ) ∘ Fin.succ) = 0 by
    funext; simp [indices],add_zero]
  rfl

lemma indices_four (u : Fin 4 → Fin n) :
    indices u = two (u 0) (u 1) + two (u 2) (u 3) := by
  rw [indices_cons,indices_cons,indices_two,← add_assoc]
  rfl

lemma deg_unit (i : Fin n) : deg (unitMI i) = 1 := by
  simpa [show deg (0 : MI n) = 0 by simp [deg]] using deg_step 0 i

def secondPattern (n : ℕ) : Pattern (@second n) 2 where
  power := address
  unique := address_inj
  degree := Sum.elim (fun _ => 1) (fun _ => 2)
  bound t := by cases t <;> simp
  exists_pair t := by cases t <;> simp [second]
  combine := by
    rintro (t|t) s hs
    · simp [second] at hs
      rw [hs,address,indices_two]
      rfl
    · simp [second] at hs
      rcases hs with rfl|rfl|rfl <;> simp [address,indices_four,splitPair,two] <;> abel
  degrees := by
    rintro (t|t) s hs
    · simp [second] at hs
      simp [hs,deg_unit]
    · simp [second] at hs
      rcases hs with rfl|rfl|rfl <;> simp [splitPair,two,deg_step,deg_unit]

lemma shift_two (z : Scalar n ℝ) (i j : Fin n) :
    shift z (two i j) = delta i (delta j z) := by
  funext x
  simp [shift,two,delta,add_assoc]

lemma second_pairing (z : Jet n (Fin q) ℝ) (t : Rows n) (α : MI n) :
    pairing (second t) z α = rows z t α := by
  cases t with
  | inl t =>
    simp [pairing,second,mean,rows]
    rfl
  | inr t =>
    simp only [pairing,mean,second,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,splitPair,shift_two,rows,gram]
    push_cast
    ring

lemma second_eq (k : ℕ) :
    formal (q := q) (@second n) k = observe k := by
  funext z p
  exact second_pairing _ _ _

lemma second_chart {O : Set (Space n)} (hO : IsOpen O) (p x : O) (k : ℕ)
    (X : SmoothInput p q) : fromMap second p x k X.val = actual p x k X.val := by
  rw [prolong second hO X.property,prolongation hO X.property,second_eq]

theorem second_threshold : SecondThreshold := by
  intro n q _ O hO p x k A B
  have hc : Fintype.card (Rows n) = qThreshold n := by
    simp [Rows,Fintype.card_sum,symSlotP_card,qThreshold]
  have he : A ↔ B := by
    unfold A B
    simp_rw [← second_chart hO p x k]
    rw [formal_smooth (secondPattern n) hO,second_eq]
  have hs (h : qThreshold n ≤ q) : B := by
    unfold B
    rw [← second_eq]
    exact interior_formal (secondPattern n) (hc.trans_le h) k
  exact ⟨fun h => ⟨he.mpr (hs h),hs h⟩,fun hk =>
    ⟨⟨smooth_bound hO p x hk,fun h => he.mpr (hs h)⟩,gromov74 n q k hk,hs⟩⟩

end Wave3.JetDimension.Graded
end
