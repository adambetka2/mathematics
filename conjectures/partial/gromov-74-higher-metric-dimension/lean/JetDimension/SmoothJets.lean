module

public import JetDimension.Submersion
public import WeightedPullbacks.Sufficiency

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

variable {T : Type} {R : T → Splits n}
    {O : Set (Space n)} {p : O} {X : Fin q → O → ℝ}

lemma shift_field {Z : O → Scalar n ℝ} (h : ScalarField (calculus p) Z) (α : MI n) :
    ScalarField (calculus p) (fun x => shift (Z x) α) := by
  refine ⟨fun b => h.good (b+α),fun i b x => ?_⟩
  simp only [shift,h.deriv,add_right_comm b (unitMI i)]

lemma field (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) (L : Splits n) :
    ScalarField (calculus p) (fun x => pairing L (liftAll p X x)) := by
  unfold pairing mean
  apply scale hO
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact ⟨fun _ => (calculus p).const_good 0,fun i _ x => congrFun ((calculus p).d_const i 0) x⟩
  | cons s L ih =>
    simp only [List.map_cons,List.sum_cons]
    refine plus hO ?_ ih
    apply total hO
    intro r
    have hr := lift_regular (hX r) hO
    exact product hO (shift_field hr _) (shift_field hr _)

lemma prolong (R : T → Splits n) (hO : IsOpen O) (hX : ∀ i, Smooth p (X i))
    (x : O) (k : ℕ) : fromMap R p x k X = formal R k (liftAll p X x) := by
  let z : O → Jet n T ℝ := fun y t => pairing (R t) (liftAll p X y)
  have hz : Holonomic (calculus p) z :=
    ⟨fun t => (field hO hX _).good,fun i t => (field hO hX _).deriv i⟩
  have he (t : T) : (fun y => z y t 0) = fun y => chart R p X y t := by
    funext y
    apply mean_congr (R t)
    intro s _
    simp [shift,liftAll,times_zero]
  funext ⟨t,b⟩
  have hh := test_word hz t (word_exists (coord b)).choose
  rw [show order (word_exists (coord b)).choose = coord b from
    funext (word_exists _).choose_spec,he] at hh
  exact congrFun hh x

lemma formal_smooth (H : Pattern R m) (hO : IsOpen O) (p x : O) (k : ℕ) :
    Set.range (fun f : SmoothInput p q => fromMap R p x k f.val) =
      Set.range (formal (q := q) R k) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f,rfl⟩
    exact ⟨_,(prolong R hO f.property x k).symm⟩
  · rintro _ ⟨z,rfl⟩
    choose X hX he using fun r => Pullbacks.exists_smooth_taylor_jet hO p x (k+m)
      (fun α => z r (coord α))
    have ht : trim k m (liftAll p X x) = trim k m z := funext fun ⟨r,b⟩ => he r b
    refine ⟨⟨X,hX⟩,?_⟩
    change fromMap R p x k X = _
    rw [prolong R hO hX,← finite H k (liftAll p X x),ht,finite H]

theorem higher_threshold : HigherThreshold := by
  intro n m q _ _ O hO p x k R A B
  have H := allPattern n m
  have he : A ↔ B := by
    unfold A B R
    rw [formal_smooth H hO]
  have hs (h : count n m ≤ q) : B :=
    interior_formal H ((cardinal n m).trans_le h) k
  refine ⟨fun h => ⟨he.mpr (hs h),hs h⟩,fun hk => ?_⟩
  have hn (h : B) : count n m ≤ q := (cardinal n m).symm.trans_le (lower H hk h)
  exact ⟨he.trans ⟨hn,hs⟩,hn,hs⟩

end Wave3.JetDimension.Graded
end
