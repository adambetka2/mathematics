module

public import gromov.curved.lift_rows

@[expose] public section

/-! All lower terms of the curved adjoint retain a strict derivative deficit under prolongation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Adjoint
open Gromov.Jets
open Gromov.Curved.Symbol

variable {n q k : ℕ} {R W : Type} [CommRing R] [Algebra ℚ R]
    [AddCommGroup W] [Module R W]
    {D : Fin n → Derivation ℚ R R} {L : Fin n → W →+ W}
    {S : Submodule R W} {X : Fin q → MI n → R}
    {Z : SymSlot n → MI n → W} {B : ℕ → Subring R}

def atZero (Z : SymSlot n → MI n → W) (s : SymSlot n) := Z s 0

def principal (X : Fin q → MI n → R) (Z : SymSlot n → MI n → W) (r : Fin q) (a : MI n) :=
  ∑ s, X r (a + pairIndex s) • Z s 0

/-- After a derivatives, the remainder has map order at most |a|+1 and density
indices b with b_i ≤ a_i+1. Coefficients in B may also include arbitrary ambient jets. -/
inductive Low (B : ℕ → Subring R) (Z : SymSlot n → MI n → W) (a : MI n) : W → Prop
  | term (s : SymSlot n) (b : MI n) (c : R) (hc : c ∈ B (deg a + 1))
      (hb : ∀ i, b i ≤ a i + 1) : Low B Z a (c • Z s b)
  | add {u v} (hu : Low B Z a u) (hv : Low B Z a v) : Low B Z a (u + v)
  | zero : Low B Z a 0

structure AdjointData (D : Fin n → Derivation ℚ R R) (L : Fin n → W →+ W) (S : Submodule R W)
    (X : Fin q → MI n → R) (Z : SymSlot n → MI n → W) (B : ℕ → Subring R)
    : Prop extends Descent.System D L S where
  mono : Monotone B
  orderD : ∀ i d x, x ∈ B d → D i x ∈ B (d+1)
  shiftX : ∀ r b i, D i (X r b) = X r (b + unitMI i)
  shiftZ : ∀ s b i, L i (Z s b) = Z s (b + unitMI i)
  coeff : ∀ r s b, X r (b + pairIndex s) ∈ B (deg b + 2)
  equation : ∀ r, ∃ v, Low B Z 0 v ∧ principal X Z r 0 + v ∈ S

omit [Algebra ℚ R] in
lemma Low.sum {T : Type} {a : MI n} (s : Finset T) {f : T → W}
    (h : ∀ t, Low B Z a (f t)) : Low B Z a (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert t u ht ih => rw [Finset.sum_insert ht]; exact .add (h t) ih

variable (A : AdjointData D L S X Z B)

include A in
lemma advance {a : MI n} {u : W} (h : Low B Z a u) (i : Fin n) :
    Low B Z (a + unitMI i) (L i u) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h₁ h₂ => rw [map_add]; exact .add h₁ h₂
  | term s b c hc hb =>
    rw [A.product,A.shiftZ]
    refine .add (.term _ _ _ ?_ ?_) (.term _ _ _ ?_ ?_)
    · rw [deg_step]
      exact A.orderD _ _ _ hc
    · intro j
      simp only [Pi.add_apply]
      have := hb j
      omega
    · rw [deg_step]
      exact A.mono (Nat.le_succ _) hc
    · intro j
      simp only [Pi.add_apply]
      have := hb j
      omega

include A in
lemma prolong (r : Fin q) (a : MI n) :
    ∃ v, Low B Z a v ∧ principal X Z r a + v ∈ S := by
  induction a using mi_induction with
  | base => exact A.equation r
  | step a i ih =>
    obtain ⟨v,hv,he⟩ := ih
    let g := fun s => X r (a + pairIndex s) • Z s (0 + unitMI i)
    have hg : Low B Z (a + unitMI i) (∑ s, g s) := by
      refine Low.sum _ fun s => .term _ _ _ ?_ ?_
      · rw [deg_step]
        exact A.coeff _ _ _
      · intro j
        simp only [Pi.add_apply,Pi.zero_apply]
        omega
    refine ⟨_,hg.add (advance A hv i),?_⟩
    have h := A.closed i _ he
    have hh : L i (principal X Z r a) = principal X Z r (a + unitMI i) + ∑ s, g s := by
      simp only [principal,map_sum,A.product,A.shiftX,A.shiftZ,g,Finset.sum_add_distrib]
      simp_rw [add_right_comm a (unitMI i)]
    rwa [map_add,hh,add_assoc] at h

include A in
lemma generated (a : MI n) :
    ∃ l : List (Fin n), ∀ s, Z s a = Descent.word L l (atZero Z s) := by
  induction a using mi_induction with
  | base => exact ⟨[],fun _ => rfl⟩
  | step a i ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨i::l,fun s => ?_⟩
    rw [← A.shiftZ,h,Descent.word]

omit [Algebra ℚ R] in
lemma Low.collect {a : Box n k} {v : W} (hv : Low B Z (coord a) v) :
    ∃ b : Cols n k → R, (∀ t, b t ∈ B (deg (coord a)+1)) ∧
      ∑ t, b t • Z t.1 (coord t.2) = v := by
  classical
  induction hv with
  | zero => exact ⟨0,fun _ => zero_mem _,by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨b,hb,rfl⟩ := h₁
    obtain ⟨c,hc,rfl⟩ := h₂
    exact ⟨b+c,fun t => add_mem (hb t) (hc t),by simp [add_smul,Finset.sum_add_distrib]⟩
  | term s b c hc hb =>
    let t : Cols n k := (s,fun i => ⟨b i,lt_of_le_of_lt (hb i) (Nat.succ_lt_succ (a i).isLt)⟩)
    refine ⟨Pi.single t c,?_,?_⟩
    · intro j
      rw [Pi.single_apply]
      split
      · exact hc
      · exact zero_mem _
    · simp [Pi.single_apply,ite_smul,t]
      rfl

end Gromov.Curved.Adjoint
end
