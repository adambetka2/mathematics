module

public import gromov.multiplier
public import gromov.prime
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section

/-! Coefficient weights for a differential version of Nakayama descent. Only finitely many derivatives enter. -/

set_option autoImplicit false
noncomputable section

open Set

namespace Gromov.Curved.Descent

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {W : Type*} [AddCommGroup W] [Module R W] {ι σ : Type*}
    {D : ι → Derivation ℚ R R} {delta : ι → W →+ W}
    {P : Ideal R} {S : Submodule R W} {e : σ → W}

/-- A factor in A i contributes i+1. A derivative can consume one unit. -/
inductive Heavy (A : ℕ → Set R) : ℕ → R → Prop
  | base (x) : Heavy A 0 x
  | add {m x y} (hx : Heavy A m x) (hy : Heavy A m y) : Heavy A m (x+y)
  | scale {m x} (c : R) (hx : Heavy A m x) : Heavy A m (c*x)
  | step {m t j x a} (ha : a ∈ A j) (hx : Heavy A m x) (ht : t ≤ j+1+m) :
      Heavy A t (a*x)

variable {A : ℕ → Set R} {x : R} {m t b : ℕ}

omit [Algebra ℚ R] in
lemma Heavy.lower (h : Heavy A m x) (ht : t ≤ m) : Heavy A t x := by
  induction h with
  | base x => rw [Nat.eq_zero_of_le_zero ht]; exact .base _
  | add _ _ h₁ h₂ => exact .add (h₁ ht) (h₂ ht)
  | scale c _ ih => exact .scale c (ih ht)
  | step ha hx he _ => exact .step ha hx (ht.trans he)

lemma Heavy.deriv (h : Heavy A m x) (ha : ∀ i j y, y ∈ A (j+1) → D i y ∈ A j)
    (i : ι) (ht : t+1 ≤ m) : Heavy A t (D i x) := by
  induction h generalizing t with
  | base => omega
  | add hx hy ih₁ ih₂ => rw [map_add]; exact .add (ih₁ ht) (ih₂ ht)
  | scale c hx ih =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (D i c)]
    exact .add (.scale c (ih ht)) (.scale _ (hx.lower (by omega)))
  | @step m u j x a h₁ h₂ h₃ ih =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm x]
    apply Heavy.add
    · by_cases hm : m = 0
      · exact .step h₁ (.base _) (by omega)
      · exact .step h₁ (ih (t := m-1) (by omega)) (by omega)
    · cases j with
      | zero => exact .scale _ (h₂.lower (by omega))
      | succ j => exact .step (ha i j _ h₁) h₂ (by omega)

omit [Algebra ℚ R] in
lemma Heavy.power {I : Ideal R} (h : Heavy A m x) (ha : ∀ j y, y ∈ A j → j < b ∧ y ∈ I)
    (hb : 0 < b) (ht : b * t ≤ m) : x ∈ I ^ t := by
  induction h generalizing t with
  | base x =>
    have : t = 0 := by
      by_contra ht'
      exact (Nat.not_lt_of_ge ht) (Nat.mul_pos hb (Nat.pos_of_ne_zero ht'))
    simp [this]
  | add hx hy ih₁ ih₂ => exact (I^t).add_mem (ih₁ ht) (ih₂ ht)
  | scale c hx ih => exact (I^t).mul_mem_left c (ih ht)
  | @step m u j x a h₁ h₂ h₃ ih =>
    obtain ⟨hj,hy⟩ := ha j a h₁
    cases t with
    | zero => simp
    | succ t =>
      rw [Nat.mul_succ] at ht
      rw [pow_succ']
      exact Ideal.mul_mem_mul hy (ih (t := t) (by omega))

def generations (D : ι → Derivation ℚ R R) (F : Set R) : ℕ → Set R
  | 0 => F
  | m+1 => ⋃ i, D i '' generations D F m

lemma generations_finite [Finite ι] {F : Set R} (hF : F.Finite) (j : ℕ) :
    (generations D F j).Finite := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [generations]
    exact finite_iUnion fun i => ih.image _

def levels (D : ι → Derivation ℚ R R) (F : Set R) (b j : ℕ) : Set R :=
  {x | j ≤ b ∧ x ∈ generations D F (b-j)}

lemma levels_deriv (D : ι → Derivation ℚ R R) (F : Set R) (b : ℕ) :
    ∀ i j y, y ∈ levels D F b (j+1) → D i y ∈ levels D F b j := by
  rintro i j y ⟨h,hy⟩
  refine ⟨by omega,?_⟩
  rw [show b-j = b-(j+1)+1 by omega,generations]
  exact mem_iUnion.mpr ⟨i,_,hy,rfl⟩

lemma high_clears [Finite ι] {F : Set R} (hF : F.Finite) (b : ℕ)
    (h : ∀ j ≤ b, generations D F j ⊆ (multipliers S e).radical) :
    ∃ m, ∀ x, Heavy (levels D F b) m x → Clears S e x := by
  let G := ⋃ i ∈ Set.Iic b, generations D F i
  have hf : G.Finite := (finite_Iic b).biUnion fun i _ => generations_finite hF i
  have hs : Ideal.span G ≤ (multipliers S e).radical :=
    Ideal.span_le.mpr (iUnion₂_subset fun i hi => h i hi)
  obtain ⟨t,ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hs
    (Submodule.fg_span hf)
  refine ⟨(b+1)*t,fun x hx => ht (hx.power ?_ (Nat.succ_pos b) le_rfl)⟩
  rintro j y ⟨hj,hy⟩
  exact ⟨by omega,Ideal.subset_span (mem_iUnion₂.mpr ⟨b-j, Nat.sub_le b j,hy⟩)⟩

end Gromov.Curved.Descent
end
