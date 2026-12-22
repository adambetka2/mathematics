module

public import Gromov.TheoryResult.Rank

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial
variable {n k q : ℕ} {S R J K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace System
variable [CharZero K] [Fintype S] {A : System n S K V} {ξ : Fin n → K}
    {f g : S → Poly n K} {v v' : V} {l l' : (S → K) → K}

def Gives (A : System n S K V) (ξ : Fin n → K) (v : V) (l : (S → K) → K) :=
  ∃ f, A.Models (fun _ => 1) 1 v f ∧ ∀ u, (∑ s, eval ξ (f s) * u s) = l u

lemma Gives.zero : A.Gives ξ 0 0 := by
  refine ⟨0,⟨0,map_zero _,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩,by simp⟩
  intros; simp

lemma Gives.add (h : A.Gives ξ v l) (h' : A.Gives ξ v' l') :
    A.Gives ξ (v+v') (fun u => l u + l' u) := by
  obtain ⟨f,⟨w,hw,hf⟩,he⟩ := h
  obtain ⟨g,⟨z,hz,hg⟩,he'⟩ := h'
  exact ⟨f+g,⟨_,by rw [map_add,hw,hz],hf.add hg⟩,
    fun u => by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,he,he']⟩

lemma Gives.smul (h : A.Gives ξ v l) (c : K) :
    A.Gives ξ (c • v) (fun u => c * l u) := by
  obtain ⟨f,⟨w,hw,hf⟩,he⟩ := h
  refine ⟨c • f,⟨_,by rw [map_smul,hw],hf.smul c⟩,fun u => ?_⟩
  simp only [Pi.smul_apply,smul_eq_C_mul,map_mul,eval_C,mul_assoc,← Finset.mul_sum,he]

lemma Gives.sub (h : A.Gives ξ v l) (h' : A.Gives ξ v' l') :
    A.Gives ξ (v-v') (fun u => l u - l' u) := by
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using h.add (h'.smul (-1))

lemma Gives.sum [Fintype R] {w : R → V} {p : R → (S → K) → K}
    (h : ∀ i, A.Gives ξ (w i) (p i)) :
    A.Gives ξ (∑ i, w i) (fun u => ∑ i, p i u) := by
  classical
  suffices ∀ t : Finset R, A.Gives ξ (∑ i ∈ t, w i) (fun u => ∑ i ∈ t, p i u) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Gives.zero
  | insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

variable (A)

lemma atom (s : S) (a : MI n) (ha : a ≤ (fun _ => 1)) (h : deg a + A.weight s = 1) :
    A.Gives ξ (A.u s a) (fun u => eval ξ (mon K a) * u s) := by
  classical
  refine ⟨Pi.single s (mon K a),⟨Finsupp.single (s,a) 1,by simp [read],?_,?_,?_⟩,?_⟩
  · intro l b hb
    have hu : a ≠ b := by rintro rfl; contradiction
    simp [hu]
  · intro l b hb
    have hu : (s,a) ≠ (l,b) := by intro ht; cases ht; omega
    rw [Finsupp.single_apply,ite_eq_right (Ne.symm hu)]
  · intro l b
    by_cases he : l = s
    · subst l
      by_cases he : b = a
      · subst b; simp [h,mon]
      simp [mon,coeff_monomial,power_inj.eq_iff,he]
    simp [he]
  · intro u
    simp [Pi.single_apply,apply_ite (eval ξ),ite_mul]

lemma heavy (s : S) (h : A.weight s = 1) : A.Gives ξ (A.u s 0) (fun u => u s) := by
  simpa using A.atom (ξ := ξ) s 0 (fun _ => Nat.zero_le _) (by simp [deg,h])

lemma first (i : Fin n) (s : S) (h : A.weight s = 0) :
    A.Gives ξ (A.u s (unitMI i)) (fun u => ξ i * u s) := by
  have hh : mon K (unitMI i) = X i := by simpa using (mon_step (K := K) 0 i)
  simpa [hh] using A.atom (ξ := ξ) s (unitMI i) (fun j => by change unitMI i j ≤ 1; simp [unitMI]; split <;> omega)
    (by simp [deg,h,unitMI])

lemma light (s : S) (h : A.weight s = 0) : A.Gives ξ (A.u s 0) 0 := by
  classical
  refine ⟨0,⟨Finsupp.single (s,0) 1,by simp [read],?_,?_,?_⟩,by simp⟩
  · intro l b hb
    have hu : (s,(0:MI n)) ≠ (l,b) := by intro he; cases he; exact hb (fun _ => Nat.zero_le _)
    rw [Finsupp.single_apply,ite_eq_right (Ne.symm hu)]
  · intro l b hb
    have hu : (s,(0:MI n)) ≠ (l,b) := by intro he; cases he; simp [h,deg] at hb
    rw [Finsupp.single_apply,ite_eq_right (Ne.symm hu)]
  · intro l b
    by_cases he : (s,(0:MI n)) = (l,b)
    · cases he; simp [h,deg]
    rw [Finsupp.single_apply,ite_eq_right (Ne.symm he)]; simp

end System

end Gromov.Theory
end
