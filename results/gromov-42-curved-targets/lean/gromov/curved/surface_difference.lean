module

public import gromov.curved.surface_resultant

@[expose] public section

/-! Vertical variations of a horizontally invariant ideal. Repeated finite differences transport high-order freedom to every lower order. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Derivation ℚ R R} {A : Data R} {P Q : Ideal R}

abbrev Der (R : Type*) [CommRing R] [Algebra ℚ R] := Derivation ℚ R R

section
variable {d : Der R} {V : ℕ → Der R} {C : R → Prop}

/-- Move one horizontal derivative across an arbitrary number of variations. -/
lemma commute_high (h : ∀ i f, V (i+1) (d f) = d (V (i+1) f) + V i f)
    (i j : ℕ) (f : R) :
    (d^[j+1]) (V (i+1) f) = (d^[j]) (V (i+1) (d f)) - (d^[j]) (V i f) := by
  rw [Function.iterate_succ_apply,eq_sub_of_add_eq (h i f).symm]
  have he (k : ℕ) (a b : R) : (d^[k]) (a-b) = (d^[k]) a - (d^[k]) b := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,map_sub,
        Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact he _ _ _

lemma high_iterate (h : ∀ i f, V (i+1) (d f) = d (V (i+1) f) + V i f)
    (hc : ∀ f, C f → C (d f)) {k : ℕ} (ht : ∀ i ≥ k, ∀ f, C f → V i f ∈ P)
    (j i : ℕ) (hi : k ≤ i) (f : R) (hf : C f) : (d^[j]) (V (i+j) f) ∈ P := by
  induction j generalizing i f with
  | zero => exact ht i hi f hf
  | succ j ih =>
    rw [← Nat.add_assoc,commute_high h,show i+j+1 = i+1+j by omega]
    exact P.sub_mem (ih _ (by omega) _ (hc _ hf)) (ih _ hi _ hf)

lemma far_zero (h : ∀ i f, V (i+1) (d f) = d (V (i+1) f) + V i f)
    {k : ℕ} {f : R} (ht : ∀ i ≥ k, V i f = 0)
    (r i : ℕ) (hi : k ≤ i) : V (i+r) ((d^[r]) f) = 0 := by
  induction r generalizing i with
  | zero => exact ht _ hi
  | succ r ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc,h,ih i hi,
      show i+r+1 = i+1+r by omega,ih _ (by omega),map_zero,add_zero]

theorem descend (h : ∀ i f, V (i+1) (d f) = d (V (i+1) f) + V i f)
    (hc : ∀ f, C f → C (d f)) {k : ℕ} (ht : ∀ i ≥ k, ∀ f, C f → V i f ∈ P)
    {f : R} (hf : C f) {m : ℕ} (hm : ∀ i ≥ m, V i f = 0)
    (a : ℕ) : V a f ∈ P := by
  let G := fun j r => (d^[j]) (V (a+j+r) ((d^[r]) f))
  have hd (r : ℕ) : C ((d^[r]) f) := by
    induction r with
    | zero => exact hf
    | succ r ih => rw [Function.iterate_succ_apply']; exact hc _ ih
  have far (j r : ℕ) (hr : k ≤ r) : G j r ∈ P := by
    unfold G
    rw [show a+j+r = (a+r)+j by omega]
    exact high_iterate h hc ht _ _ (by omega) _ (hd _)
  have he (j r : ℕ) : G (j+1) r = G j (r+1) - G j r := by
    unfold G
    rw [Function.iterate_succ_apply' (f := d) (n := r),show a+(j+1)+r = a+j+r+1 by omega,
      commute_high h,← Nat.add_assoc]
  have H (j : ℕ) (hj : j ≤ m) : ∀ r, G j r ∈ P := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro r
      unfold G
      rw [far_zero h hm _ _ (by omega)]
      have hz (s : ℕ) : (d^[s]) 0 = 0 := by
        induction s with
        | zero => rfl
        | succ s ih => rw [Function.iterate_succ_apply',ih,map_zero]
      rw [hz]; exact P.zero_mem
    | of_succ j hj ih =>
      intro r
      by_cases hr : k ≤ r
      · exact far j r hr
      have hh : r ≤ k := by omega
      clear hr
      induction hh using Nat.decreasingInduction with
      | self => exact far _ _ le_rfl
      | of_succ r hr ihr =>
        have hx := ih r
        rw [he] at hx
        have H' := P.sub_mem ihr hx
        rwa [sub_sub_cancel] at H'
  exact H 0 (Nat.zero_le _) 0
end

end Gromov.Curved.Surface
end
