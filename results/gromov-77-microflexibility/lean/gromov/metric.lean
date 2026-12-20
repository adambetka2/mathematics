module

public import gromov.obstruction
public import Mathlib.Data.Finset.Sym
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact Euclidean Gram map and the lower bound for its linearization
on prolonged jets. The values of X itself need never be divided by. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

variable {n q : ℕ} {S T U K : Type} [Field K]
variable {C : Calculus n U K} {A : Op n U S T K}

/-- A bound on the order at derivative zero propagates to all derivatives. -/
theorem Prolonged.loss_of_value (hA : Prolonged C A) (m : ℕ)
    (val : ∀ x z t, (∀ s c, (∀ i, c i ≤ m) → z s c = 0) → A x z t 0 = 0) :
    Loss A m := by
  intro x z t a
  revert x z
  induction a using mi_induction with
  | base =>
    intro x z h
    exact val x z t (fun s c hc => h s c (by simpa using hc))
  | step a i ih =>
    intro x z h
    have old : ∀ x, A x z t a = 0 := by
      intro y
      apply ih
      intro s c hc
      refine h s c fun j => ?_
      simp only [Pi.add_apply]
      have := hc j
      omega
    rw [hA.shift_of_zero z t a i old x]
    refine ih x _ fun s c hc => h s (c + unitMI i) fun j => ?_
    simp only [Pi.add_apply]
    have := hc j
    omega

theorem Prolonged.translation (hA : Prolonged C A) (s : S)
    (val : ∀ x t, A x (spike s 0) t 0 = 0) :
    ∀ x, A x (spike s 0) = 0 := by
  intro x
  funext t a
  change A x (spike s 0) t a = 0
  revert x
  induction a using mi_induction with
  | base => exact fun x => val x t
  | step a i ih =>
    intro x
    have miss : ¬∃ b, (0 : MI n) = b + unitMI i := by
      rintro ⟨b, hb⟩
      have := congrFun hb i
      simp [unitMI] at this
    rw [hA.shift_of_zero _ t a i ih x, shift_spike_miss s _ i miss, map_zero]
    rfl

abbrev SymSlot (n : ℕ) := Sym2 (Fin n)

theorem symSlot_card (n : ℕ) : Fintype.card (SymSlot n) = slots n := by
  change (Finset.univ : Finset (Sym2 (Fin n))).card = _
  rw [← Finset.sym2_univ, Finset.card_sym2, Finset.card_univ, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rfl

def gram (X : Jet n (Fin q) K) (i j : Fin n) : K :=
  ∑ r, X r (unitMI i) * X r (unitMI j)

def variation (X Y : Jet n (Fin q) K) (i j : Fin n) : K :=
  ∑ r, (X r (unitMI i) * Y r (unitMI j) + X r (unitMI j) * Y r (unitMI i))

theorem gram_expansion (X Y : Jet n (Fin q) K) (u : K) (i j : Fin n) :
    gram (X + u • Y) i j = gram X i j + u * variation X Y i j + u^2 * gram Y i j := by
  simp only [gram, variation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Only the zeroth equation is specified. The Spencer identity propagates
the bound and the vanishing on translations to arbitrary derivative orders. -/
def Linearizes (X : U → Jet n (Fin q) K) (D : Op n U (Fin q) (SymSlot n) K) : Prop :=
  ∀ x z i j, D x z (Sym2.mk i j) 0 = variation (X x) z i j

theorem metric_threshold [Nonempty U] (hn : 0 < n)
    (X : U → Jet n (Fin q) K)
    {D : Op n U (Fin q) (SymSlot n) K} {R : Op n U (SymSlot n) (Fin q) K}
    (lin : Linearizes X D) (hD : Prolonged C D) (hR : Prolonged C R)
    (inv : ∀ x y, D x (R x y) = y) : slots n < q := by
  have : Nonempty (SymSlot n) :=
    Fintype.card_pos_iff.mp (by rw [symSlot_card]; exact slots_pos hn)
  have hd : Loss D 1 := by
    refine hD.loss_of_value 1 ?_
    intro x z t h
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    have he (r : Fin q) (l : Fin n) : z r (unitMI l) = 0 :=
      h r _ (fun k => by unfold unitMI; split <;> omega)
    rw [lin x z i j]
    simp [variation, he]
  have trans : ∀ x r, D x (spike r 0) = 0 := by
    intro x r
    refine hD.translation r ?_ x
    intro y t
    refine Quot.inductionOn t ?_
    rintro ⟨i, j⟩
    have he (l : Fin n) : unitMI l ≠ 0 :=
      fun h => (unitMI_pos l).ne (congrArg toLex h.symm)
    rw [lin y _ i j]
    simp [variation, spike, he]
  have bound := strict_threshold hD hR hd inv trans
  rwa [symSlot_card, Fintype.card_fin] at bound

end Gromov.Jets
end
