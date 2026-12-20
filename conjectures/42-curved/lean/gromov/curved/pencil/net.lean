module

public import gromov.curved.pencil.blind
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Three parameters always admit a nonzero combination with a blind rank-one state, over an algebraically closed field. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
namespace Barrier
variable {K : Type} [Field K] {Ω : Form K} {x y : K} {v w : I → K}

open Matrix
def combine (F : Cut → Form K) (a : Cut → K) : Form K :=
  fun i j => ∑ k, a k * F k i j

def first : Cut → Cut := ![0,0,1]
def last : Cut → Cut := ![1,2,2]

def test (F : Cut → Form K) (x y : K) : Matrix Cut Cut K :=
  Matrix.of fun c k => restrict (F k) x y (first c) (last c)

lemma combine_skew {F : Cut → Form K} (h : ∀ i, skew (F i)) (a : Cut → K) :
    skew (combine F a) := by
  intro i j
  simp only [combine,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [h k i j,mul_neg]

lemma restrict_skew (h : skew Ω) (x y : K) (i j : Cut) :
    restrict Ω x y i j = - restrict Ω x y j i := by
  unfold restrict
  conv_lhs =>
    rw [h (e i) (e j),h (e i) (o j),h (o i) (e j),h (o i) (o j)]
  ring

lemma linear (F : Cut → Form K) (x y : K) (a : Cut → K) (c : Cut) :
    restrict (combine F a) x y (first c) (last c) = (test F x y *ᵥ a) c := by
  simp only [restrict,combine,test,mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [CharZero K]

lemma isotropic {F : Cut → Form K} (h : ∀ i, skew (F i)) {a : Cut → K}
    (ht : test F x y *ᵥ a = 0) : Isotropic (combine F a) x y := by
  have hh (i : Cut) : restrict (combine F a) x y (first i) (last i) = 0 := by
    rw [linear,ht]; rfl
  have hs := restrict_skew (combine_skew h a) x y
  have hd (i : Cut) : restrict (combine F a) x y i i = 0 := by
    have hu := hs i i
    linear_combination hu / 2
  have h₀ : restrict (combine F a) x y 0 1 = 0 := hh 0
  have h₁ : restrict (combine F a) x y 0 2 = 0 := hh 1
  have h₂ : restrict (combine F a) x y 1 2 = 0 := hh 2
  have h₃ := (hs 1 0).trans (by rw [h₀,neg_zero])
  have h₄ := (hs 2 0).trans (by rw [h₁,neg_zero])
  have h₅ := (hs 2 1).trans (by rw [h₂,neg_zero])
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hd,h₀,h₁,h₂,h₃,h₄,h₅]

open Polynomial

def poly (F : Cut → Form K) (X Y : K[X]) : Matrix Cut Cut K[X] :=
  Matrix.of fun c k =>
    let i := first c
    let j := last c
    X * (X * C (F k (e i) (e j)) + Y * C (F k (e i) (o j))) +
    Y * (X * C (F k (o i) (e j)) + Y * C (F k (o i) (o j)))

omit [CharZero K] in
lemma specialization (F : Cut → Form K) (A B : K[X]) (t : K) :
    (poly F A B).det.eval t = (test F (A.eval t) (B.eval t)).det := by
  change evalRingHom t _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply,poly,test,restrict]

omit [CharZero K] in
lemma homogeneous (F : Cut → Form K) (x y a : K) :
    (test F (a*x) (a*y)).det = a^6 * (test F x y).det := by
  have he : test F (a*x) (a*y) = (a^2) • test F x y := by
    ext i j
    simp only [test,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,restrict]
    ring
  rw [he,det_smul,show Fintype.card Cut = 3 by decide,← pow_mul]

variable [IsAlgClosed K]

omit [CharZero K] in
lemma same_eval (P : K[X]) (h : ∀ t, P.eval t ≠ 0) (a b : K) :
    P.eval a = P.eval b := by
  have he : P.degree = 0 := by
    by_contra ht
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P ht
    exact h x hx
  have hd : P.natDegree = 0 := Nat.eq_zero_of_le_zero
    (natDegree_le_of_degree_le (by rw [he]; simp))
  rw [eq_C_of_natDegree_eq_zero hd,eval_C,eval_C]

theorem root (F : Cut → Form K) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ (test F x y).det = 0 := by
  by_contra! h
  have h₁ (t : K) : (poly F X 1).det.eval t ≠ 0 := by
    rw [specialization,eval_X,eval_one]; exact h _ _ (.inr one_ne_zero)
  have h₂ (t : K) : (poly F 1 X).det.eval t ≠ 0 := by
    rw [specialization,eval_X,eval_one]; exact h _ _ (.inl one_ne_zero)
  have hu := same_eval _ h₁ 2 1
  have hv := same_eval _ h₂ 2⁻¹ 1
  simp only [specialization,eval_X,eval_one] at hu hv
  have he := homogeneous F 1 2⁻¹ 2
  rw [mul_one,mul_inv_cancel₀ (by norm_num),hu,hv] at he
  apply h 1 1 (.inl one_ne_zero)
  linear_combination (-1/63) * he

theorem obstruction (F : Cut → Form K) (h : ∀ i, skew (F i)) :
    ∃ a : Cut → K, a ≠ 0 ∧ ∃ v : I → K, product v ≠ 0 ∧ Silent (combine F a) (product v) := by
  obtain ⟨x,y,hn,he⟩ := root F
  obtain ⟨a,ha,ht⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  exact ⟨a,ha,blind (isotropic h ht) hn⟩

end Barrier

end Gromov.Curved.Conormal.Pencil
end
