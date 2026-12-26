module

public import WeightedPullbacks.NormalShapes

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

lemma slot_comm (i j : Fin n) : slotOf i j = slotOf j i := by
  apply Subtype.ext
  exact Multiset.coe_eq_coe.mpr (List.Perm.swap j i [])

lemma pair_eq (i j : Fin n) : orderTwo (slotOf i j) = unitMI i + unitMI j := by
  rcases indices i j with ⟨h,g⟩|⟨h,g⟩ <;> simp [orderTwo,h,g,add_comm]

lemma triple_deg (i j k : Fin n) : deg (unitMI i + unitMI j + unitMI k) = 3 := by
  rw [deg_step, ← pair_eq, orderTwo_deg]

def compensate (B : Shape n d) (i j k : Fin n) : Vec n :=
  fun l => -(B (slotOf i j) ⬝ᵥ B (slotOf k l))

lemma exchange {B : Shape n d} {Q : Submodule ℝ (Vec d)} (hB : Gauss Q B) (i j k : Fin n) :
    compensate B i j k = compensate B k j i := by
  funext l
  simp only [compensate,slot_comm i j,slot_comm k j,hB.commute j i k l]

lemma pair_compensate {B : Shape n d} (i j k l a : Fin n)
    (h : unitMI i + unitMI j = unitMI k + unitMI l) :
    compensate B i j a = compensate B k l a := by
  rw [← pair_eq,← pair_eq] at h
  funext b
  simp only [compensate, orderTwo_inj h]

lemma triple_compensate {B : Shape n d} {Q : Submodule ℝ (Vec d)} (hB : Gauss Q B)
    (i j k x y z : Fin n)
    (h : unitMI i + unitMI j + unitMI k = unitMI x + unitMI y + unitMI z) :
    compensate B i j k = compensate B x y z := by
  have he : k = x ∨ k = y ∨ k = z := by
    by_contra! hne
    have hh := congrFun h k
    simp [unitMI,hne] at hh
  rcases he with rfl|rfl|rfl
  · rw [exchange hB k y z]
    have hx : unitMI i + unitMI j + unitMI k = unitMI z + unitMI y + unitMI k :=
      h.trans (by ac_rfl)
    exact pair_compensate _ _ _ _ _ (add_right_cancel hx)
  · rw [show compensate B x k z = compensate B k x z by funext b; simp only [compensate, slot_comm x k],
      exchange hB k x z]
    have hx : unitMI i + unitMI j + unitMI k = unitMI z + unitMI x + unitMI k :=
      h.trans (by ac_rfl)
    exact pair_compensate _ _ _ _ _ (add_right_cancel hx)
  · exact pair_compensate _ _ _ _ _ (add_right_cancel h)

def third (i : Fin n × Fin n × Fin n) := unitMI i.1 + unitMI i.2.1 + unitMI i.2.2

lemma correct {U : Columns n d} {B : Shape n d} (hB : Gauss (project U).ker B)
    (hu : Function.Surjective (project U)) :
    ∃ Z : MI n → Vec d, ∀ i j k,
      project U (Z (unitMI i + unitMI j + unitMI k)) = compensate B i j k := by
  classical
  choose L hL using hu
  let R (a : MI n) : Vec d :=
    if h : ∃ t, third t = a then
      L (compensate B h.choose.1 h.choose.2.1 h.choose.2.2) else 0
  refine ⟨R, fun i j k => ?_⟩
  have hh : ∃ t, third t = unitMI i + unitMI j + unitMI k := ⟨(i,j,k),rfl⟩
  simp only [R,dite_eq_left hh,hL]
  exact triple_compensate hB _ _ _ _ _ _ hh.choose_spec

structure Level (U : Columns n d) (B : Shape n d) (z : Maps n d) : Prop where
  first : gradient z = U
  second : ∀ t r, Frame.second z r t = B t r
  third : ∀ i j k, project U (fun r => z r (unitMI i + unitMI j + unitMI k)) =
    compensate B i j k

lemma level {U : Columns n d} {B : Shape n d} (hB : Gauss (project U).ker B)
    (hu : Function.Surjective (project U)) : ∃ z, Level U B z := by
  obtain ⟨Z,hZ⟩ := correct hB hu
  obtain ⟨y,hy,hy'⟩ := prescribe U (fun r t => B t r)
  let z : Maps n d := fun r b => if deg b = 3 then Z b r else y r b
  refine ⟨z,⟨?_,?_,?_⟩⟩
  · rw [← hy]
    funext r i
    have hi : deg (unitMI i) = 1 := by simp [unitMI,deg]
    simp [gradient,z,hi]
  · intro t r
    have hh := congrFun (congrFun hy' r) t
    simpa [second,z,orderTwo_deg] using hh
  · intro i j k
    simpa only [z,triple_deg, ↓reduceIte] using hZ i j k

end Wave3.Pullbacks.Frame
end
