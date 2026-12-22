module

public import Gromov.TheoryResult.Forms

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

variable {n q : ℕ} {S K : Type} [Field K] [CharZero K]

abbrev Stream (n q : ℕ) (K : Type) := Fin q → MI n → K

def Chain (F : Frame n K) (x : Stream n q K) :=
  ∀ i r a, F.D i (x r a) = x r (a+unitMI i)

def Mobile (x : Stream n q K) :=
  ∀ r a, ∃ δ : Diff K, ∀ t b, δ (x t b) = if (t,b) = (r,a) then 1 else 0

variable {F : Frame n K} {x : Stream n q K}

lemma Chain.read (h : Chain F x) (r : Fin q) (a : MI n) :
    F.jet (d (x r 0)) a = d (x r a) := by
  induction a using mi_induction with
  | base => simp
  | step a i ih => rw [F.jet_step,ih,act_d,h]

def atD (δ : Diff K) : Form K →ₗ[K] K where
  toFun := fun v => v δ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma atD_d (δ : Diff K) (x : K) : atD δ (d x) = δ x := rfl

lemma Mobile.free (m : Mobile x) (h : Chain F x)
    (u : S → Form K) (w : S → ℕ) (j : Fin q → S)
    (hu : ∀ r, u (j r) = d (x r 0)) : (F.system u w).Free j := by
  intro k
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  obtain ⟨δ,hδ⟩ := m t.1 (coord t.2)
  have he := congrArg (atD δ) hc
  simp only [Frame.system,hu,h.read,map_sum,map_smul,atD_d,hδ,smul_eq_mul,map_zero,
    Prod.mk.injEq,coord_injective.eq_iff] at he
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)] at he
  · simpa using he
  · intro l _ hl
    simp [show ¬(l.1 = t.1 ∧ l.2 = t.2) from fun hh => hl (Prod.ext hh.1 hh.2)]

def Fixed (v : S → K) := ∀ δ : Diff K, ∀ i, δ (v i) = 0

end Gromov.Theory
end
