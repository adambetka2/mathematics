module
public import wave3.jet_dimension.proof
public import gromov.partial_result

@[expose] public section
noncomputable section
namespace Wave3.JetDimension
open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.HigherIsometric HigherOrderPDE.Waring
variable {n q k : ℕ} {O : Set (Space n)} {p : O} {f g : O → Scalar n ℝ}

lemma plus (hO : IsOpen O) (hf : ScalarField (calculus p) f) (hg : ScalarField (calculus p) g) :
    ScalarField (calculus p) (fun x a => f x a + g x a) := by
  refine ⟨fun a => (frame hO p).good_add _ _ (hf.good a) (hg.good a), ?_⟩
  intro i a x
  rw [(frame hO p).sum i _ _ (hf.good a) (hg.good a), hf.deriv, hg.deriv]

lemma scale (hO : IsOpen O) (c : ℝ) (hf : ScalarField (calculus p) f) :
    ScalarField (calculus p) (fun x a => c * f x a) := by
  have hc := (calculus p).const_good c
  refine ⟨fun a => (frame hO p).good_mul _ _ hc (hf.good a), ?_⟩
  intro i a x
  rw [(frame hO p).product i _ _ hc (hf.good a), hf.deriv, (calculus p).d_const]
  simp

lemma product (hO : IsOpen O) (hf : ScalarField (calculus p) f) (hg : ScalarField (calculus p) g) :
    ScalarField (calculus p) (fun x => times (f x) (g x)) := by
  refine ⟨regular_product (frame hO p) hf hg.good, ?_⟩
  intro i a x
  have e := defect_product (frame hO p) hf hg.good i x a
  have hz : defect (calculus p) i g x = 0 := by
    funext b
    exact sub_eq_zero.mpr (hg.deriv i b x)
  rw [hz,times_zero_right] at e
  exact sub_eq_zero.mp e

lemma total (hO : IsOpen O) (F : Fin q → O → Scalar n ℝ)
    (hF : ∀ r, ScalarField (calculus p) (F r)) :
    ScalarField (calculus p) (fun x a => ∑ r, F r x a) := by
  induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => (calculus p).const_good 0,fun i _ x => congrFun ((calculus p).d_const i 0) x⟩
  | @insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    exact plus hO (hF r) ih

variable {X : Fin q → O → ℝ}
lemma gram_field (hO : IsOpen O) (hX : ∀ r, Smooth p (X r)) (I : Fin 4 → Fin n) :
    ScalarField (calculus p) (fun x => gram (liftAll p X x) I) := by
  unfold gram
  apply total hO
  intro r
  have hr := lift_regular (hX r) hO
  exact product hO ((hr.delta _).delta _) ((hr.delta _).delta _)

lemma row_field (hO : IsOpen O) (hX : ∀ r, Smooth p (X r)) (t : Rows n) :
    ScalarField (calculus p) (fun x a => rows (liftAll p X x) t a) := by
  cases t with
  | inl t =>
    simp only [rows]
    apply total hO
    intro r
    have hr := lift_regular (hX r) hO
    exact product hO (hr.delta _) (hr.delta _)
  | inr t =>
    simp only [rows]
    exact scale hO _ (plus hO (plus hO (gram_field hO hX _) (gram_field hO hX _))
      (gram_field hO hX _))

def chartGram (p : O) (X : Fin q → O → ℝ) (I : Fin 4 → Fin n) (x : O) : ℝ :=
  ∑ r, partialD p (I 0) (partialD p (I 1) (X r)) x *
    partialD p (I 2) (partialD p (I 3) (X r)) x

def chartRows (p : O) (X : Fin q → O → ℝ) (x : O) : Rows n → ℝ
  | .inl t => ∑ r, partialD p (repT t 0) (X r) x * partialD p (repT t 1) (X r) x
  | .inr t =>
    let I := repT t
    (1 / 3 : ℝ) * (chartGram p X I x + chartGram p X ![I 0,I 2,I 1,I 3] x +
      chartGram p X ![I 0,I 3,I 1,I 2] x)

theorem row_zero (hO : IsOpen O) (hX : ∀ r, Smooth p (X r)) (x : O) (t : Rows n) :
    rows (liftAll p X x) t 0 = chartRows p X x t := by
  have one (i : Fin n) (r : Fin q) : delta i (liftAll p X x r) 0 = partialD p i (X r) x := by
    have e := lift_word (hX r) hO [i] x
    rw [order_cons,show order ([] : List (Fin n)) = 0 by funext j; simp [order]] at e
    exact e
  have two (i j : Fin n) (r : Fin q) :
      delta i (delta j (liftAll p X x r)) 0 = partialD p i (partialD p j (X r)) x := by
    have e := lift_word (hX r) hO [i,j] x
    rw [order_cons,order_cons,show order ([] : List (Fin n)) = 0 by funext l; simp [order],
      add_right_comm] at e
    exact e
  cases t <;> simp only [rows,chartRows,chartGram,gram,times_zero,two,one]

def actual (p x : O) (k : ℕ) (X : Fin q → O → ℝ) : Data n k :=
  fun a => lift p (fun y => chartRows p X y a.1) x (coord a.2)

theorem prolongation (hO : IsOpen O) (hX : ∀ r, Smooth p (X r)) (x : O) (k : ℕ) :
    actual p x k X = observe k (liftAll p X x) := by
  have h : Holonomic (calculus p) (fun y => rows (liftAll p X y)) :=
    ⟨fun t => (row_field hO hX t).good,fun i t => (row_field hO hX t).deriv i⟩
  funext ⟨t,a⟩
  have e := test_word h t (word_exists (coord a)).choose
  rw [show order (word_exists (coord a)).choose = coord a from
    funext (word_exists (coord a)).choose_spec] at e
  simp_rw [row_zero hO hX] at e
  exact congrFun e x

theorem smooth_bound (hO : IsOpen O) (p x : O) (hk : (q+1)*n*2 < k)
    (hi : (interior (Set.range (fun X : {X : Fin q → O → ℝ // ∀ r, Smooth p (X r)} =>
      actual p x k X.val))).Nonempty) : qThreshold n ≤ q := by
  apply gromov74 n q k hk
  apply hi.mono
  apply interior_mono
  rintro _ ⟨X,rfl⟩
  exact ⟨liftAll p X.val x,(prolongation hO X.property x k).symm⟩
end Wave3.JetDimension
