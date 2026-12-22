module

public import Gromov.TheoryResult.Box

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial
variable {n k q : ℕ} {S R J K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Matrix

namespace System
variable [CharZero K] {L : Type} [Fintype L] [Fintype S] [Fintype R] [Fintype J]
    {A : System n S K V} {ξ : Fin n → K} {M : Matrix R S K}
    {j : J → S} {c : L → S}

def Free (A : System n S K V) (j : J → S) :=
  ∀ k : ℕ, LinearIndependent K (fun t : J × Box n k => A.u (j t.1) (coord t.2))

def Supports (A : System n S K V) (ξ : Fin n → K) (M : Matrix R S K) :=
  ∀ r, ∃ f, A.Models (fun _ => 1) 1 0 f ∧ ∀ s, eval ξ (f s) = M r s

theorem rank (h : A.Supports ξ M) (hj : A.Free j)
    (hi : Function.Injective (M.submatrix id c).mulVec) :
    Fintype.card L + Fintype.card J ≤ Fintype.card S := by
  classical
  obtain ⟨r,hr⟩ := select_rows _ hi
  choose f hf he using fun i => h (r i)
  have heq : (pencil f ξ).submatrix id c = (M.submatrix id c).submatrix r id := by
    ext i l
    exact he i _
  rw [← heq] at hr
  let k := (Fintype.card S + 1) * n + 1
  let x : J × Box n k → Row n S K := fun t => Finsupp.single (j t.1,coord t.2) 1
  have hx : LinearIndependent K (A.read ∘ x) := by
    simpa only [Function.comp_def,read,x,Finsupp.linearCombination_single,one_smul] using
      (show LinearIndependent K (fun t : J × Box n k => A.u (j t.1) (coord t.2)) from hj k)
  choose w hw ht using fun t : L × Box n k => (hf t.1).more (coord t.2)
  have hw' := independent ht (mon_shifts (polynomial_rows hr) k)
  apply count A.read hx hw' hw _ _ (by unfold k; omega)
  · rintro ⟨l,a⟩ s b ⟨i,hi⟩
    have hh : coord a ≠ b := by
      intro hh
      have h' : coord a i < k := (a i).isLt
      rw [hh] at h'; omega
    simp [x,hh]
  · rintro ⟨l,a⟩ s b ⟨i,hi⟩
    refine (ht (l,a)).bound s b (fun hb => ?_)
    have hx : b i ≤ 1 + coord a i := hb i
    have h' : coord a i < k := (a i).isLt
    omega

omit [CharZero K] [Fintype S] [Fintype R] [Fintype J] in
lemma augment (hi : Function.Injective (M.submatrix id c).mulVec) (s : S)
    (hs : ¬∃ z, M.submatrix id c *ᵥ z = fun i => M i s) :
    Function.Injective (M.submatrix id (fun t : Option L => t.elim s c)).mulVec := by
  apply (injective_iff_map_eq_zero (M.submatrix id (fun t : Option L => t.elim s c)).mulVecLin).mpr
  intro b hb
  let z : L → K := fun t => b (some t)
  have he (i) : M i s * b none + (M.submatrix id c *ᵥ z) i = 0 := by
    have hu := congrFun hb i
    simp only [mulVecLin_apply,mulVec,dotProduct,Fintype.sum_option,submatrix_apply,id_eq,
      Option.elim_none,Option.elim_some,Pi.zero_apply] at hu
    exact hu
  have hz : b none = 0 := by
    by_contra hn
    refine hs ⟨-(b none)⁻¹ • z,?_⟩
    rw [mulVec_smul]
    funext i
    rw [Pi.smul_apply,eq_neg_of_add_eq_zero_right (he i),smul_eq_mul,neg_mul_neg,
      mul_comm (M i s),inv_mul_cancel_left₀ hn]
  have hx : z = 0 := hi (by ext i; simpa [hz] using he i)
  funext t
  cases t with
  | none => exact hz
  | some l => exact congrFun hx l

theorem contains (h : A.Supports ξ M) (hj : A.Free j)
    (hi : Function.Injective (M.submatrix id c).mulVec)
    (hc : Fintype.card L + Fintype.card J = Fintype.card S) (s : S) :
    ∃ z, M.submatrix id c *ᵥ z = fun i => M i s := by
  by_contra ht
  have hu := rank h hj (augment hi s ht)
  rw [Fintype.card_option] at hu
  omega

end System

end Gromov.Theory
end
