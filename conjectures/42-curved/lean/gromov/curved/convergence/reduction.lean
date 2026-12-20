module

public import gromov.curved.convergence.cancel

@[expose] public section

/-! Finite division inside an ideal. Each stage raises a lower bound
on the weight of the remainder without increasing the total budget. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n k t : ℕ} {ι : Type} [Fintype ι] {J : Ideal (Germ n)}
  {g : ι → Germ n} {a : ι → Multi n} {f : Germ n} {m : ℝ} {u : ι → Germ n}

def combination (g u : ι → Germ n) := ∑ i, u i * g i

def Step (g : ι → Germ n) (a : ι → Multi n) (f : Germ n) (k : ℕ) (m : ℝ) (t : ℕ)
    (u : ι → Germ n) : Prop :=
  let r := f - combination g u
  (∀ b, weight b < t → coeff b r.val = 0) ∧
  ∃ c : ℝ, Bound r.val k c ∧ c ≤ m ∧
    ∀ i, Bound (u i).val k ((m-c) / price k (g i).val (a i))

structure Divisors (J : Ideal (Germ n)) (g : ι → Germ n) (a : ι → Multi n) : Prop where
  mem : ∀ i, g i ∈ J
  initial : ∀ i, Initial (g i).val (a i)
  cover : ∀ r ∈ J, ∀ b, Initial r.val b → ∃ i, a i ≤ b

lemma start (hf : Bound f.val k m) : Step g a f k m 0 (fun _ => 0) := by
  simp only [Step,combination,zero_mul,Finset.sum_const_zero,sub_zero]
  exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,m,hf,le_rfl,fun _ => by
    rw [sub_self,zero_div]; exact bound_zero _ _⟩

lemma tail_in_ideal (h : Divisors J g a) (hf : f ∈ J) (u : ι → Germ n) :
    f - combination g u ∈ J :=
  J.sub_mem hf (J.sum_mem fun i _ => J.mul_mem_left _ (h.mem i))

def chunk (r d : Germ n) (b c : Multi n) : Germ n :=
  ⟨divider r.val d.val b c,mono_converges _ _⟩

lemma combination_update (g u : ι → Germ n) (i : ι) (v : Germ n) [DecidableEq ι] :
    combination g (u + Pi.single i v) = combination g u + v * g i := by
  simp [combination,Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul]

def Stable (a : ι → Multi n) (t : ℕ) (u v : ι → Germ n) : Prop :=
  ∀ i b, weight (b+a i) < t → coeff b (v i).val = coeff b (u i).val

lemma progress (h : Divisors J g a) (hf : f ∈ J)
    (ht : ∀ i, Bound (rest (g i).val (a i)) k (price k (g i).val (a i)))
    (hu : Step g a f k m t u) : ∃ v, Step g a f k m (t+1) v ∧ Stable a t u v := by
  classical
  let r := f - combination g u
  obtain ⟨hz,c,hc,hcm,hw⟩ := hu
  by_cases hr : r.val = 0
  · exact ⟨u,⟨fun b _ => by change coeff b r.val = 0; rw [hr,map_zero],c,hc,hcm,hw⟩,
      fun _ _ _ => rfl⟩
  obtain ⟨b,hb⟩ := initial_exists hr
  have htb : t ≤ weight b := le_of_not_gt fun he => hb.1 (hz b he)
  obtain ⟨i,hi⟩ := h.cover r (tail_in_ideal h hf u) b hb
  let v := chunk r (g i) b (a i)
  refine ⟨u + Pi.single i v,?_,?_⟩
  · have he : f - combination g (u + Pi.single i v) = r - v * g i := by
      rw [combination_update,← sub_sub]
    unfold Step
    rw [he]
    refine ⟨fun x hx => division_advances hb (h.initial i) hi _ (by omega),
      c - mass k r.val b / 2,division_decreases hc (h.initial i) hi (ht i),?_,?_⟩
    · exact (sub_le_self _ (half_pos (mass_pos k hb.1)).le).trans hcm
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Pi.add_apply,Pi.single_eq_same]
        apply ((hw i).add (divider_bound k r.val (h.initial i) hi)).weaken
        rw [← add_div,sub_sub_eq_add_sub]
        exact le_of_eq (by ring)
      · rw [Pi.add_apply,Pi.single_eq_of_ne hj,add_zero]
        exact (hw j).weaken (div_le_div_of_nonneg_right
          (sub_le_sub_left (sub_le_self _ (half_pos (mass_pos k hb.1)).le) _)
          (price_pos k (h.initial j)).le)
  · intro j x hx
    by_cases hj : j = i
    · subst j
      rw [Pi.add_apply,Pi.single_eq_same]
      change coeff x ((u i).val + divider r.val (g i).val b (a i)) = _
      have hne : x ≠ b-a i := fun e => by rw [e,tsub_add_cancel_of_le hi] at hx; omega
      rw [map_add,divider,coeff_monomial,ite_eq_right hne,add_zero]
    · rw [Pi.add_apply,Pi.single_eq_of_ne hj,add_zero]

end Gromov.Curved.Convergence
