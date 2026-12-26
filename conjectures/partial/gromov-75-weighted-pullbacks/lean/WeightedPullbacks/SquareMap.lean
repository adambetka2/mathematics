module

public import WeightedPullbacks.Triangular
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}
open Wave3.JetDimension (Input pad cutJet agrees product_agrees)

abbrev Pair (n a d k : ℕ) := Input n a k × Input n d k

def squaredJet (w : Maps n a) : Maps n a := fun i => times (w i) (w i)

def output (c : Assignment a d) (n k : ℕ) (u : Pair n a d k) :=
  observe c n k (squaredJet (pad u.1),pad u.2)

def truncate (k : ℕ) (w : Maps n a) (z : Maps n d) : Pair n a d k := (cutJet k w,cutJet k z)

lemma pad_small (w : Maps n a) (i : Fin a) (b : Box n (k+2)) (e : MI n) (he : e ≤ coord b) :
    pad (cutJet k w) i e = w i e := by
  have hh (j : Fin n) : e j < k+2 := (he j).trans_lt (b j).isLt
  simp only [pad,dite_eq_left hh]
  rfl

lemma output_eq (c : Assignment a d) (k : ℕ) (w : Maps n a) (z : Maps n d) :
    output c n k (truncate k w z) = observe c n k (squaredJet w,z) := by
  rw [← factor c (squaredJet w) z k]
  have hw : cutJet k (squaredJet (pad (cutJet k w))) = cutJet k (squaredJet w) := by
    funext ⟨i,b⟩
    refine product_agrees _ _ _ _ _ ?_ ?_ <;> intro e he <;>
      exact pad_small w i b e he
  change observe c n k (squaredJet (pad (cutJet k w)),pad (cutJet k z)) = _
  rw [← factor c (squaredJet (pad (cutJet k w))) (pad (cutJet k z)) k,hw]
  have hz : cutJet k (pad (cutJet k z)) = cutJet k z := by
    funext ⟨i,b⟩
    exact pad_small z i b _ le_rfl
  rw [hz]

lemma smooth_times {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → Scalar n ℝ) (b : MI n)
    (hf : ∀ a, ContDiff ℝ 1 fun x => f x a) (hg : ∀ a, ContDiff ℝ 1 fun x => g x a) :
    ContDiff ℝ 1 fun x => times (f x) (g x) b := by
  induction b using mi_induction generalizing f g with
  | base => simp only [times_zero]; exact (hf 0).mul (hg 0)
  | step b i ih =>
    simp only [times_next]
    exact (ih (fun x => delta i (f x)) g (fun a => hf _) hg).add
      (ih f (fun x => delta i (g x)) hf (fun a => hg _))

lemma smooth_pad (r : Fin a) (b : MI n) :
    ContDiff ℝ 1 fun u : Input n a k => pad u r b := by
  unfold pad
  by_cases h : ∀ i, b i < k+2
  · simp only [dite_eq_left h]; exact contDiff_apply _ _ _
  · simp only [dite_eq_right h]; exact contDiff_const

lemma smooth_output (c : Assignment a d) (n k : ℕ) : ContDiff ℝ 1 (output c n k) := by
  refine contDiff_pi.mpr ?_
  rintro ⟨t,b⟩
  simp only [output,observe,rows]
  apply ContDiff.sum
  intro r _
  have gr (β : MI n) : ContDiff ℝ 1 fun u : Pair n a d k => gram (pad u.2) r t β := by
    unfold gram
    apply smooth_times <;> intro m <;> exact (smooth_pad r _).comp contDiff_snd
  cases h : c r with
  | none => exact gr _
  | some i =>
    simp only [term,squaredJet]
    apply smooth_times _ _ _ _ gr
    intro m
    apply smooth_times <;> intro e <;> exact (smooth_pad i _).comp contDiff_fst

lemma lift_square {O : Set (Space n)} {p : O} {f : O → ℝ} (hO : IsOpen O)
    (hf : Smooth p f) (x : O) :
    lift p (fun y => f y ^ 2) x = times (lift p f x) (lift p f x) := by
  have hf' := Wave3.JetDimension.product hO (lift_regular hf hO) (lift_regular hf hO)
  have hz : Holonomic (calculus p) (fun y (_ : Unit) => times (lift p f y) (lift p f y)) :=
    ⟨fun _ => hf'.good,fun i _ => hf'.deriv i⟩
  funext b
  have e := test_word hz () (word_exists b).choose
  rw [show order (word_exists b).choose = b from funext (word_exists b).choose_spec] at e
  simp_rw [times_zero,lift_zero hf hO,← sq] at e
  exact congrFun e x

lemma actual_superset (c : Assignment a d) {O : Set (Space n)} (hO : IsOpen O) (p x : O)
    (k : ℕ) : Set.range (output c n k) ⊆ Squared c p x k := by
  have lift_any {r : ℕ} (u : Input n r k) :
      ∃ U : Fields p r, cutJet k (liftAll p U.val x) = u := by
    choose g hg he using (fun i => exists_smooth_taylor_jet hO p x (k+2) (fun b => u (i,b)))
    exact ⟨⟨g,hg⟩,funext fun ⟨i,b⟩ => he i b⟩
  rintro _ ⟨⟨w,z⟩, rfl⟩
  obtain ⟨W,rfl⟩ := lift_any w
  obtain ⟨Z,rfl⟩ := lift_any z
  refine ⟨(W,Z),?_⟩
  change actual c p x k (fun i y => W.val i y ^ 2) Z.val =
    output c n k (truncate k (liftAll p W.val x) (liftAll p Z.val x))
  rw [prolongation c (W := fun i y => W.val i y ^ 2) hO (fun i y => (W.property i y).pow 2) Z.property x k,
    output_eq]
  have he : liftAll p (fun i y => W.val i y ^ 2) x = squaredJet (liftAll p W.val x) :=
    funext fun i => lift_square hO (W.property i) x
  rw [he]

end Wave3.Pullbacks.Frame
end
