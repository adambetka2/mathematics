module
public import Mathlib.Tactic.IntervalCases
public import wave3.higher_freeness.statement
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Finset
def degree {k : ℕ} (a : Orders k) := a.val.1 + a.val.2
abbrev Parity (k b : ℕ) := {a : Orders k // degree a % 2 = b}
abbrev Layer (m b : ℕ) := Σ i : Fin m, Fin (2*i.val+3-b)
variable {k b m s : ℕ}

def layers (hb : b ≤ 1) (hm : m = (k+b)/2) : Layer m b ≃ Parity k b where
  toFun := fun ⟨i,j⟩ => ⟨⟨(j.val,2*i.val+2-b-j.val),by simp only; omega⟩,by
    simp only [degree]; omega⟩
  invFun := fun ⟨⟨⟨u,v⟩,hu⟩,hp⟩ => by
    change (u+v)%2 = b at hp
    change 1 ≤ u+v ∧ u+v ≤ k at hu
    exact ⟨⟨(u+v-1)/2,by omega⟩,⟨u,by simp only; omega⟩⟩
  left_inv := by
    rintro ⟨i,j⟩
    apply Sigma.ext
    · apply Fin.ext; simp only [id]; omega
    · apply (Fin.heq_ext_iff (by simp only [id]; omega)).mpr; rfl
  right_inv := by
    rintro ⟨⟨⟨u,v⟩,hu⟩,hp⟩
    change (u+v)%2 = b at hp
    change 1 ≤ u+v ∧ u+v ≤ k at hu
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> simp only [id]; omega

lemma layer_card (m b : ℕ) (hb : b ≤ 1) :
    Fintype.card (Layer m b) = m * (m + (2-b)) := by
  simp only [Layer,Fintype.card_sigma,Fintype.card_fin]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    interval_cases b <;> simp <;> ring

lemma parity_card (k b : ℕ) (hb : b ≤ 1) :
    Nat.card (Parity k b) = ((k+b)/2)*((k+b)/2+(2-b)) := by
  rw [← Nat.card_congr (layers hb (show (k+b)/2 = _ from rfl)),Nat.card_eq_fintype_card]
  exact layer_card _ _ hb

abbrev Row (s : ℕ) (J : Type) := Fin s ⊕ Fin s ⊕ J

structure Layout (k b s : ℕ) (J : Type) where
  ix : Row s J ≃ Orders k
  minor : ∀ i, degree (ix (.inl i)) % 2 = 1-b
  major : ∀ i, degree (ix (.inr i)) % 2 = b
  bound : b ≤ 1

variable {J : Type} [Fintype J]

/-- Reserve prescribed distinct columns of the larger parity for the
auxiliary curves. Each of the two remaining lists has length s. -/
theorem layout (hb : b ≤ 1) (aux : J → Orders k) (hinj : Function.Injective aux)
    (haux : ∀ j, degree (aux j) % 2 = b)
    (hsmall : Nat.card (Parity k (1-b)) = s)
    (hbig : Nat.card (Parity k b) = s + Fintype.card J) :
    ∃ L : Layout k b s J, ∀ j, L.ix (.inr (.inr j)) = aux j := by
  classical
  have : Finite (Parity k b) := Finite.of_equiv _ (layers hb rfl)
  have : Finite (Parity k (1-b)) := Finite.of_equiv _ (layers (by omega : 1-b ≤ 1) rfl)
  let := Fintype.ofFinite (Parity k b)
  let := Fintype.ofFinite (Parity k (1-b))
  rw [Nat.card_eq_fintype_card] at hsmall hbig
  let a : J → Parity k b := fun j => ⟨aux j,haux j⟩
  let e := Equiv.ofInjective a (fun i j h => hinj (congrArg Subtype.val h))
  have hc : Fintype.card ↥(Set.range a)ᶜ = s := by
    rw [Fintype.card_compl_set,← Fintype.card_congr e,hbig,Nat.add_sub_cancel]
  let rest := (Fintype.equivFinOfCardEq hc).symm
  let maj := ((Equiv.sumCongr rest e).trans (Equiv.sumComm _ _)).trans
    (Equiv.Set.sumCompl (Set.range a))
  let small := (Fintype.equivFinOfCardEq hsmall).symm
  let flip : Parity k (1-b) ≃ {i : Orders k // ¬degree i % 2 = b} :=
    Equiv.subtypeEquivRight fun i => by omega
  let ix := ((Equiv.sumCongr (small.trans flip) maj).trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCompl fun i : Orders k => degree i % 2 = b)
  exact ⟨⟨ix,fun i => (small i).property,fun i => (maj i).property,hb⟩,fun j => rfl⟩
end Wave3.HigherFreeness
