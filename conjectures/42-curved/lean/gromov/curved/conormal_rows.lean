module

public import gromov.curved.conormal_vertical
public import gromov.curved.conormal_obstruction

@[expose] public section

/-! A rank-one map variation in a single row gives the determinant with that row replaced by the corresponding square. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

open Matrix
variable [Fintype ι] {κ σ : Type} [Fintype κ] [Fintype σ] [DecidableEq σ]
    {W : Type} [AddCommGroup W] [Module R W] {L : ι → W →+ W}
    {S : Submodule R W} {U : κ → ι → R} {e : σ → W} {slot : ι → ι → σ}
    {H : κ → ι → ι → R}

variable {d : Derivation ℚ R R}

omit [Fintype σ] in
lemma dx_prod (d : Derivation ℚ R R) (a : σ → MvPolynomial ι R) (s : Finset σ)
    (h : ∀ i ∈ s, dx d (a i) = 0) : dx d (∏ i ∈ s, a i) = 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,← C_1,dx_C]; simp
  | insert t s ht ih =>
    rw [Finset.prod_insert ht,dx_mul,h t (Finset.mem_insert_self _ _),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),mul_zero,zero_mul,add_zero]

lemma dx_int (d : Derivation ℚ R R) (z : ℤ) :
    dx d (z : MvPolynomial ι R) = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial ι R),dx_C,Derivation.map_intCast,map_zero]

lemma fixed_det (M : Matrix σ σ (MvPolynomial ι R)) (h : ∀ i j, dx d (M i j) = 0) :
    dx d M.det = 0 := by
  rw [det_apply',← deriv_apply,map_sum]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [deriv_apply,dx_mul,dx_int,
    dx_prod _ _ _ (fun j _ => h _ j)]
  simp

lemma moving_det (M : Matrix σ σ (MvPolynomial ι R)) (k : σ)
    (h : ∀ i, i ≠ k → ∀ j, dx d (M i j) = 0) :
    dx d M.det = (M.updateRow k fun j => dx d (M k j)).det := by
  rw [← det_transpose,← det_transpose (M.updateRow _ _),
    det_apply',det_apply',← deriv_apply,map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [transpose_apply]
  rw [deriv_apply,dx_mul,dx_int,zero_mul,zero_add]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => (M.updateRow k (fun j => dx d (M k j))) j (π j))
      (Finset.mem_univ k),dx_mul]
  rw [dx_prod _ _ _ (fun j hj => h j (Finset.mem_erase.mp hj).1 _),mul_zero,add_zero]
  simp only [updateRow_apply,ite_true]
  congr 1
  exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm

def square (slot : ι → ι → σ) (u : ι → R) : σ → MvPolynomial ι R :=
  fun s => C (∑ i, ∑ j, u i * u j * unitRows R (slot i j) s)

omit [Algebra ℚ R] [Fintype σ] in
lemma square_pair (slot : ι → ι → σ) (u v : ι → R) :
    square slot (u+v) + square slot (u-v) =
    (square slot u + square slot u) + (square slot v + square slot v) := by
  funext s
  simp only [square,Pi.add_apply,Pi.sub_apply,← map_add,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def displacement (M : Matrix σ σ (MvPolynomial ι R)) (k : σ)
    (slot : ι → ι → σ) (u : ι → R) := (M.updateRow k (square slot u)).det

omit [Algebra ℚ R] in
lemma displacement_pair (M : Matrix σ σ (MvPolynomial ι R)) (k : σ)
    (slot : ι → ι → σ) (u v : ι → R) :
    displacement M k slot (u+v) + displacement M k slot (u-v) =
    (displacement M k slot u + displacement M k slot u) +
    (displacement M k slot v + displacement M k slot v) := by
  unfold displacement
  rw [← det_updateRow_add,square_pair,det_updateRow_add,det_updateRow_add,det_updateRow_add]


omit [Algebra ℚ R] [Fintype σ] in
lemma polar [DecidableEq ι] (slot : ι → ι → σ) (h : ∀ i j, slot i j = slot j i) (i j : ι) :
    square (R := R) slot (unitRows R i + unitRows R j) =
      square slot (unitRows R i) + square slot (unitRows R j) +
      (unitRows _ (slot i j) + unitRows _ (slot i j)) := by
  classical
  have he (a b : ι) (s : σ) :
      ∑ l, ∑ m, unitRows R a l * unitRows R b m * unitRows R (slot l m) s =
        unitRows R (slot a b) s := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      · simp [unitRows]
      · intro t _ ht
        simp [unitRows,Pi.single_eq_of_ne ht]
    · intro t _ ht
      simp [unitRows,Pi.single_eq_of_ne ht]
  funext s
  simp only [square,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,he,h j i,map_add]
  have hc : C (unitRows R (slot i j) s) = unitRows (MvPolynomial ι R) (slot i j) s := by
    simp [unitRows,Pi.single_apply,apply_ite C]
  rw [hc]
  ring

variable {K : Type} [Field K] {p : R →+* K} {ξ : ι → K}

def Integral (u : ι → R) := ∀ i, ∃ z : ℤ, u i = (z : R)

omit [Fintype ι] [Algebra ℚ R] in
lemma Integral.add {u v : ι → R} (h : Integral u) (k : Integral v) : Integral (u+v) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := k i
  exact ⟨a+b,by rw [Pi.add_apply,ha,hb,Int.cast_add]⟩

omit [Fintype ι] [Algebra ℚ R] in
lemma Integral.sub {u v : ι → R} (h : Integral u) (k : Integral v) : Integral (u-v) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := k i
  exact ⟨a-b,by rw [Pi.sub_apply,ha,hb,Int.cast_sub]⟩

omit [Fintype ι] [Algebra ℚ R] in
lemma integral_unit [DecidableEq ι] (i : ι) : Integral (unitRows R i) := by
  intro j
  by_cases h : j = i
  · exact ⟨1,by simp [unitRows,h]⟩
  exact ⟨0,by simp [unitRows,h]⟩

theorem moving_square (M : Matrix σ σ (MvPolynomial ι R)) (k : σ)
    (slot : ι → ι → σ) (h : ∀ i j, slot i j = slot j i)
    {i j : ι} (ha : eval₂Hom p ξ (M.adjugate (slot i j) k) ≠ 0) :
    ∃ u : ι → R, Integral u ∧ eval₂Hom p ξ (displacement M k slot u) ≠ 0 := by
  classical
  let _ : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ R)).injective).mp inferInstance
  by_contra! hz
  have hi := hz (unitRows R i) (integral_unit i)
  have hj := hz (unitRows R j) (integral_unit j)
  have ht := hz (unitRows R i + unitRows R j) ((integral_unit _).add (integral_unit _))
  unfold displacement at ht hi hj
  rw [polar slot h i j,det_updateRow_add,det_updateRow_add,det_updateRow_add,
    map_add,map_add,map_add,hi,hj,zero_add,zero_add,← two_mul] at ht
  rw [adjugate_apply] at ha
  exact mul_ne_zero two_ne_zero ha ht

end Gromov.Curved.Conormal
end
