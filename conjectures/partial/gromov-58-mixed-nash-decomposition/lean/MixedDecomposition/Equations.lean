module

public import MixedDecomposition.Minor
public import Gromov.Ordinary

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Gromov.Universal MvPolynomial

lemma word_scalar (s : ℝ) (w : Row n d) (L : List (Fin n)) :
    wordD d L ((C s : RingX n d) • w) = (C s : RingX n d) • wordD d L w := by
  induction L generalizing w with
  | nil => rfl
  | cons i L ih =>
    change wordD d L (next d i _) = _ • wordD d L (next d i w)
    rw [next_product]
    have hz : rationalTotal d i (C s) = 0 := by
      change Universal.total d i (C s) = 0
      simp
    rw [hz,zero_smul,zero_add,ih]

lemma word_unit (t : SymSlot n) (y : MI n) (L : List (Fin n)) :
    wordD d L (Finsupp.single (t,y) 1) =
      Finsupp.single (t,y + order L) 1 := by
  induction L generalizing y with
  | nil =>
    have he : order ([] : List (Fin n)) = 0 := by ext; simp [order]
    rw [he,add_zero]
    rfl
  | cons i L ih =>
    change wordD d L (next d i _) = _
    rw [next_single,Derivation.map_one_eq_zero,Finsupp.single_zero,zero_add]
    simp only [inc,ih,order_cons,add_assoc,add_comm (unitMI i)]

def squareRow (d : ℕ) (u : Direction n) : Row n d :=
  ∑ t : SymSlot n, (C (quad u t) : RingX n d) • valueRow d t

def flowRow (r : Fin d) (u : Direction n) : Row n d :=
  ∑ i, ∑ t : SymSlot n, (C (link i u t) : RingX n d) •
    next d i (Finsupp.single (t,0) (X (r,0)))

def bareRow (n : ℕ) (r : Fin d) : Row n d :=
  (C (1/2 : ℝ) : RingX n d) • Universal.F n d r

def equation (U : Fin a → Direction n) (b : ℕ) : Vars a (a+b) → Row n (a+b) :=
  Sum.elim (fun i => squareRow _ (U i))
    (Fin.addCases (fun i => flowRow (Fin.castAdd b i) (U i))
      (fun j => bareRow n (Fin.natAdd a j)))

def readRow (U : Fin a → Direction n) (b : ℕ)
    (t : Vars a (a+b) × Box n k) : Row n (a+b) :=
  wordD _ (word_exists (coord t.2)).choose (equation U b t.1)

lemma square_test (Z : Jet n (Fin d) ℝ) (u : Slot n → ℝ)
    (v : Direction n) (α : Box n k) :
    atJet Z (test d u (wordD d (word_exists (coord α)).choose (squareRow d v))) =
      pair (cut α (restrictDensity k u)) (quad v) := by
  have ha : order (word_exists (coord α)).choose = coord α :=
    funext (word_exists _).choose_spec
  have hc (r : ℝ) : atJet Z (C r) = r := MvPolynomial.eval_C _
  simp only [squareRow,valueRow,map_sum,word_scalar,word_unit,ha,zero_add,map_smul,
    smul_eq_mul,test_single,one_mul,map_mul,hc]
  apply Finset.sum_congr rfl
  intro t _
  have he : ∀ i, coord α i < k+1 := fun i => Nat.lt_succ_of_lt (α i).isLt
  change _ = _ * extend (restrictDensity k u) t (coord α)
  rw [extend,dite_eq_left he]
  rfl

lemma weight_test (Z : Jet n (Fin d) ℝ) (u : Slot n → ℝ)
    (r : Fin d) (i : Fin n) (t : SymSlot n) (α : Box n k) :
    atJet Z (test d u (wordD d (word_exists (coord α)).choose
      (next d i (Finsupp.single (t,0) (X (r,0)))))) =
      times (extend (restrictDensity k u) t) (Z r) (coord α + unitMI i) := by
  let L := (word_exists (coord α)).choose
  have hd : ∀ j, (i :: L).count j = (coord α + unitMI i) j := by
    intro j
    by_cases h : i = j
    · subst j; simp [L,(word_exists _).choose_spec,unitMI]
    · simp [L,(word_exists _).choose_spec,unitMI,h,Ne.symm h]
  rw [← agrees u t α i,times_word _ _ _ _ hd]
  have ht := word_test Z u r t (i::L) 0 0
  simp only [add_zero] at ht
  exact ht

lemma flow_test (Z : Jet n (Fin d) ℝ) (u : Slot n → ℝ)
    (r : Fin d) (v : Direction n) (α : Box n k) :
    atJet Z (test d u (wordD d (word_exists (coord α)).choose (flowRow r v))) =
      flow v k (Z r) (restrictDensity k u) α := by
  have hc (s : ℝ) : atJet Z (C s) = s := MvPolynomial.eval_C _
  simp only [flowRow,map_sum,word_scalar,map_smul,smul_eq_mul,map_mul,hc,weight_test,flow_apply]

theorem read_test (U : Fin a → Direction n) (Z : Jet n (Fin (a+b)) ℝ) (u : Slot n → ℝ)
    (t : Vars a (a+b) × Box n k) :
    atJet Z (test (a+b) u (readRow U b t)) =
      pencil U b k (1,Z) (restrictDensity k u) t := by
  rcases t with ⟨i|r,α⟩
  · simp only [readRow,equation,Sum.elim_inl,square_test,algebraic,one_mul]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [readRow,equation,Sum.elim_inr,Fin.addCases_left,flow_test,transport]
    · rw [ordinary]
      simp only [readRow,equation,Sum.elim_inr,Fin.addCases_right,bareRow,word_scalar]
      exact observed_test Z u (Fin.natAdd a j) α

end Wave3.Mixed.Adjoint
end
