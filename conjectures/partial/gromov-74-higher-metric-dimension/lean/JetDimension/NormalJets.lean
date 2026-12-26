module

public import JetDimension.MeanProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {O : Set (Space n)} {p x : O} {X : Fin q → O → ℝ}
    {t : Labels n m} {j : ℕ} {z : Jet n (Fin q) ℝ}

lemma chart_plain (p x : O) (X : Fin q → O → ℝ) (t : Labels n m) :
    chart components p X x t = Formula.eval (liftAll p X x) (plain t) := by
  rw [plain,Formula.eval_average]
  apply mean_congr
  intro s _
  simp [Formula.eval,mixed,shift,liftAll,times_zero]

lemma normal_smooth (hO : IsOpen O) (hX : ∀ i, Smooth p (X i))
    (h : independent t.1.val (liftAll p X x)) :
    ContDiffAt ℝ ∞ (fun u => normal (liftAll p X (retract p u)) t) x.val := by
  have he : Formula.good (liftAll p X x) (.sub (plain t) (offset t)) :=
    ⟨plain_good _ _,offset_good h⟩
  apply (Formula.chart_smooth hO hX he).congr_of_eventuallyEq
  filter_upwards [h.chart hO hX] with v hv
  exact normal_eq hv

lemma quotient_eq (hO : IsOpen O) (hX : ∀ i, Smooth p (X i))
    (h : independent t.1.val (liftAll p X x)) (b : Box n k) :
    quotientOutput m k p x X (t,b) = corrected (liftAll p X x) t (coord b) := by
  have he : Formula.good (liftAll p X x) (.sub (plain t) (offset t)) :=
    ⟨plain_good _ _,offset_good h⟩
  have hs := Formula.lift_eq hO hX (fun u => normal (liftAll p X u) t) he (coord b)
    (by filter_upwards [h.chart hO hX] with v hv; exact normal_eq hv)
  have hp := Formula.lift_eq (x := x) hO hX (fun u => chart components p X u t) (plain_good _ t)
    (coord b) (Eventually.of_forall fun _ => chart_plain _ _ _ _)
  have hq := congrFun (prolong (components (m := m)) hO hX x k) (t,b)
  rw [Formula.jet_sub,Formula.eval,← hp] at hs
  change fromMap components p x k X (t,b) = pairing (components t) (liftAll p X x) (coord b) at hq
  unfold fromMap at hq
  rw [hq] at hs
  exact hs

def normalOutput (m k : ℕ) (z : Jet n (Fin q) ℝ) : Output n k (Labels n m) :=
  fun i => corrected z i.1 (coord i.2)

lemma normal_finite (m k : ℕ) (z : Jet n (Fin q) ℝ) :
    normalOutput m k (unpack (trim k m z)) = normalOutput m k z := by
  funext ⟨t,b⟩
  exact congrArg₂ (· - ·) (congrFun (finite (allPattern n m) k z) (t,b)) (change_cut z t b)

lemma normal_agrees (hO : IsOpen O) (hX : ∀ i, Smooth p (X i))
    (h : independent j (liftAll p X x)) (hm : m ≤ j+1) (k : ℕ) :
    quotientOutput m k p x X = normalOutput m k (liftAll p X x) := by
  funext ⟨t,b⟩
  exact quotient_eq hO hX (h.mono (by omega)) b

lemma cut_vector (z : Jet n (Fin q) ℝ) (a : MI n) (ha : deg a < k+m) :
    vector (unpack (trim k m z)) a = vector z a := by
  have he : ∀ i, a i < k+m := fun i => (entry_le a i).trans_lt ha
  unfold vector
  simp only [unpack,dite_eq_left he]
  rfl

lemma cut_independent (z : Jet n (Fin q) ℝ) (hj : j < k+m) :
    independent j (unpack (trim k m z)) ↔ independent j z := by
  have hh (i : Steps n j) : vector (unpack (trim k m z)) (key i) = vector z (key i) :=
    cut_vector _ _ (by rw [deg_key]; omega)
  simp only [independent,hh]

lemma quotientImage_mono (hj : j ≤ d) (p x : O) :
    quotientImage m q k d p x ⊆ quotientImage m q k j p x := by
  rintro _ ⟨X,hX,hs,hh,rfl⟩
  exact ⟨X,hX,hs,hh.mono hj,rfl⟩

end Wave3.JetDimension.Graded
end
